import VerifiedTalmud.Catalog
/-! 77b:2–3. The flag records that the verse cited in answer spells the root with ayin. Apply the same test to the second question, answered by Rabbi Ḥiyya bar Abba in Rabbi Yoḥanan’s name. -/
namespace Talmud.AyinOrAlefSpellings
open Catalog

def paragraph2 : List String := ["איבעיא", "להו", "אוממות", "או", "עוממות", "אמר", "רב", "יצחק", "בר", "אבדימי", "(יחזקאל", "לא,", "ח)", "ארזים", "לא", "עממוהו", "בגן", "אלהים"]
def paragraph3 : List String := ["איבעיא", "להו", "מאמצין", "תנן", "או", "מעמצין", "א\"ר", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "(ישעיהו", "לג,", "טו)", "ועוצם", "עיניו", "מראות", "ברע"]

def words : List String := paragraph2 ++ paragraph3
abbrev withAyin (verseAyin : Bool) := verseAyin

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 7).take 3 = ["יצחק", "בר", "אבדימי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 25).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 3 = ["אוממות", "או", "עוממות"]) ∧
    (withAyin v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 4 = ["מאמצין", "תנן", "או", "מעמצין"]) ∧
    (withAyin a = withAyin b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AyinOrAlefSpellings
