import AutoMath.TriangularStripNineData
namespace AutoMath.TriangularStripNine
theorem data_ok : allOk data data = true := by decide +kernel
theorem start_in : inTree data 0 0 0 0 = true := by decide +kernel
theorem start_v : vOf data 0 0 0 0 = 16384 := by decide +kernel
end AutoMath.TriangularStripNine
