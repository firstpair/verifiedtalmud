import VerifiedTalmud.Catalog
/-! 40a:14. The first describes displacement and the second contrasts one leg within the loin with one above it. One thigh is longer in the first case. The second compares unsplit hooves to those of a donkey or horse. -/
namespace Talmud.DistinguishingTheFourBlemishes
open Catalog

def words : List String := ["והשחול", "והכסול", "וכו':", "ת\"ר", "איזהו", "כסול", "ואיזהו", "שחול", "שחול", "שנשמטה", "יריכו", "כסול", "שרגלו", "אחד", "בתוך", "הכסל", "ורגלו", "אחד", "ע\"ג", "הכסל", "תנא", "השרוע", "והקלוט", "שרוע", "שנשתרבב", "לו", "יריכו", "קלוט", "שרגליו", "קלוטות", "כשל", "חמור", "וכשל", "סוס:"]

abbrev signs391 := [("shahul","dislocation"),("kasul","uneven position"),("sarua","elongation"),("kalut","closed hooves")]

theorem textualCase  :
    ((words.drop 8).take 3 = ["שחול", "שנשמטה", "יריכו"] ∧
     (words.drop 11).take 9 = ["כסול", "שרגלו", "אחד", "בתוך", "הכסל", "ורגלו", "אחד", "ע\"ג", "הכסל"]) ∧
    (signs391.take 2 = [("shahul","dislocation"),("kasul","uneven position")]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 4 = ["שרוע", "שנשתרבב", "לו", "יריכו"] ∧
     (words.drop 27).take 7 = ["קלוט", "שרגליו", "קלוטות", "כשל", "חמור", "וכשל", "סוס:"]) ∧
    (signs391.drop 2 = [("sarua","elongation"),("kalut","closed hooves")]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DistinguishingTheFourBlemishes
