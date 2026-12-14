import VerifiedTalmud.Catalog
/-! 23a:10–11. The first flag says Rabbi Meir’s view is followed, the second that the form’s eyes resemble a human’s. Rabba bar bar Ḥana reports Rabbi Yoḥanan that for Rabbi Meir the reason is the resemblance of the eyes. Rabbi Meir is written in abbreviation and is not linked. A snake’s eyeball is round like a human’s, so on this reason Rabbi Meir should count it too; the rule depends on his view once the eyes resemble a human’s. -/
namespace Talmud.EyesLikeAHumansInTheMisshapenBirth
open Catalog

def paragraph10 : List String := ["(אמר)", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "היינו", "טעמא", "דר\"מ", "הואיל", "ועיניהם", "דומות", "כשל", "אדם"]
def paragraph11 : List String := ["אלא", "מעתה", "המפלת", "דמות", "נחש", "תהא", "אמו", "טמאה", "לידה", "הואיל", "וגלגל", "עינו", "עגולה", "כשל", "אדם", "וכי", "תימא", "הכי", "נמי", "ליתני", "נחש"]

def words : List String := paragraph10 ++ paragraph11
abbrev childbirthImpure (meirView eyesLikeHuman : Bool) : Bool := meirView && eyesLikeHuman

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 5 = ["הואיל", "ועיניהם", "דומות", "כשל", "אדם"]) ∧
    (childbirthImpure true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 6 = ["הואיל", "וגלגל", "עינו", "עגולה", "כשל", "אדם"]) ∧
    (childbirthImpure m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.EyesLikeAHumansInTheMisshapenBirth
