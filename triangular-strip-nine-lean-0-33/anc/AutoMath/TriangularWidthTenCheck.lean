import AutoMath.TriangularWidthTenData
namespace AutoMath.TriangularWidthTen
theorem data_ok : allOk data data = true := by decide +kernel
theorem start_in : inTree data 0 0 = true := by decide +kernel
end AutoMath.TriangularWidthTen
