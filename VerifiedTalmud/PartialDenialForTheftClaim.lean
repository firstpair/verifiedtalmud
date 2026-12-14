import VerifiedTalmud.Catalog
/-! 106b:21. The flags mark denial of part and admission of part. The record stores whether each requires partial admission. The text says only that this differs from Rabbi Ḥiyya bar Yosef. -/
namespace Talmud.PartialDenialForTheftClaim
open Catalog

def words : List String := ["ואמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "הטוען", "טענת", "גנב", "בפקדון", "אינו", "חייב", "עד", "שיכפור", "במקצת", "ויודה", "במקצת", "מאי", "טעמא", "דאמר", "קרא", "(שמות", "כב,", "ח)", "כי", "הוא", "זה", "ופליגא", "דר'", "חייא", "בר", "יוסף", "דאמר", "ר'", "חייא", "בר", "יוסף"]

abbrev oathLiable (deniesPart admitsPart : Bool) := deniesPart && admitsPart
abbrev requiresPartialAdmission (p : Person) : Option Bool := if p = «rabbi-yochanan-b-napacha» then some true else if p = «rav-hiyya-b-yosef» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 30).take 3 = ["חייא", "בר", "יוסף"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 11).take 7 = ["אינו", "חייב", "עד", "שיכפור", "במקצת", "ויודה", "במקצת"]) ∧
    (oathLiable true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 30).take 3 = ["חייא", "בר", "יוסף"]) ∧
    (requiresPartialAdmission «rabbi-yochanan-b-napacha» = some true ∧ requiresPartialAdmission «rav-hiyya-b-yosef» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartialDenialForTheftClaim
