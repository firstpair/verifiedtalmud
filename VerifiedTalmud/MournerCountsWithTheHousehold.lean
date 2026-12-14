import VerifiedTalmud.Catalog
/-! 22a:1–2. The first flag marks that the principal member of the household went to the cemetery; the second that another mourner arrived while he was away. Only together do they raise the question. The first flag marks the principal member’s absence, the second that the mourner came from nearby. Rabbi Yoḥanan, reported by Rabbi Ḥiyya bar Abba, says the absence changes nothing. The baraita that says he counts alone is not modeled. -/
namespace Talmud.MournerCountsWithTheHousehold
open Catalog

def paragraph1 : List String := ["הלך", "גדול", "הבית", "לבית", "הקברות", "מהו"]
def paragraph2 : List String := ["תא", "שמע", "דאמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "אפילו", "הלך", "גדול", "הבית", "לבית", "הקברות", "מונה", "עמהן", "מונה", "עמהן", "והתניא", "מונה", "לעצמו"]

def words : List String := paragraph1 ++ paragraph2
abbrev askedCase (principalAtCemetery cameDuringAbsence : Bool) := principalAtCemetery && cameDuringAbsence
abbrev countsWithHousehold (principalAway cameFromNear : Bool) := cameFromNear || (principalAway && cameFromNear)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 8).take 8 = ["דאמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 4 = ["אמר", "רבי", "יוחנן", "אפילו"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["הלך", "גדול", "הבית", "לבית", "הקברות", "מהו"]) ∧
    (askedCase true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 8 = ["אפילו", "הלך", "גדול", "הבית", "לבית", "הקברות", "מונה", "עמהן"]) ∧
    (countsWithHousehold true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.MournerCountsWithTheHousehold
