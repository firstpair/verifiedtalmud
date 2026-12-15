import VerifiedTalmud.Catalog
/-! 2:6:3. “Divide into three parts”: the distances must be equal, so a stretch of 90 units splits into thirds of 30. From Hebron to Shechem must equal from Shechem to Qedesh: each of the three equal segments of a 90-unit stretch is 30. -/
namespace Talmud.CitiesOfRefugeInEqualThirds
open Catalog

def words : List String := ["וְשִׁלַּשְׁתָּ.", "שֶׁיְּהוּ", "מְשׁוּלָּשׁוֹת.", "כְּדֵי", "שֶׁתְּהֵא", "מֵחֶבְרוּן", "לִיהוּדָה", "כְּמֵחֵבְרוֹן", "לִשְׁכֶם", "וּמֵחֵבְרוֹן", "לִשְׁכֶם", "כְּמִשְׁכֶם", "לְקֶדֶשׁ."]

abbrev third (total : Nat) : Nat := total / 3

theorem textualCase  :
    ((words.drop 3).take 4 = ["כְּדֵי", "שֶׁתְּהֵא", "מֵחֶבְרוּן", "לִיהוּדָה"]) ∧
    (third 90 = 30 ∧ third 90 * 3 = 90) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["וּמֵחֵבְרוֹן", "לִשְׁכֶם", "כְּמִשְׁכֶם"]) ∧
    (third 90 + third 90 + third 90 = 90) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CitiesOfRefugeInEqualThirds
