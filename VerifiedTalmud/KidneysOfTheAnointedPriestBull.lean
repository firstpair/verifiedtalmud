import VerifiedTalmud.Catalog
/-! 41b:2–3. Code the school of Rav, which derives the rule, as 1 and the school of Rabbi Yishmael as 2. Rav Pappa is the one addressed. A true flag marks the bull of the anointed priest; false marks the bull for a communal error, where they are left out as a king shortens the account of a friend’s offence. -/
namespace Talmud.KidneysOfTheAnointedPriestBull
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "רב", "הונא", "בריה", "דרב", "נתן", "לרב", "פפא", "והא", "תנא", "פר", "יוה\"כ", "לכל", "מה", "שאמר", "בענין", "קאמר", "תנאי", "היא", "תנא", "דבי", "רב", "מרבי", "הכי", "תנא", "דבי", "רבי", "ישמעאל", "לא", "מרבי", "הכי"]
def paragraph3 : List String := ["תנא", "דבי", "רבי", "ישמעאל", "מפני", "מה", "נאמרו", "יותרת", "ושתי", "כליות", "בפר", "כהן", "משיח", "ולא", "נאמרו", "בפר", "העלם", "דבר", "של", "צבור", "משל", "למלך", "בשר", "ודם", "שזעם", "על", "אוהבו", "ומיעט", "בסרחונו", "מפני", "חיבתו"]

def words : List String := paragraph2 ++ paragraph3
abbrev schools (derives : Bool) : Nat := if derives then 1 else 2
abbrev statedIn (anointedPriest : Bool) := anointedPriest

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 3).take 4 = ["הונא", "בריה", "דרב", "נתן"]) else
  if p = «rav-pappa» then decide ((words.drop 7).take 2 = ["לרב", "פפא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 28).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 20).take 12 = ["תנא", "דבי", "רב", "מרבי", "הכי", "תנא", "דבי", "רבי", "ישמעאל", "לא", "מרבי", "הכי"]) ∧
    (a = schools true → b = schools false → a ≠ b ∧ b = 2) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  subst h1 h2
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 36).take 16 = ["מפני", "מה", "נאמרו", "יותרת", "ושתי", "כליות", "בפר", "כהן", "משיח", "ולא", "נאמרו", "בפר", "העלם", "דבר", "של", "צבור"]) ∧
    (statedIn b = true ↔ b = true ∧ statedIn false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.KidneysOfTheAnointedPriestBull
