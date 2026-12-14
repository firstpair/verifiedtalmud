import VerifiedTalmud.Catalog
/-! 62a:4–5. Record the chain stated in the paragraph. Record the chain stated in the next paragraph. -/
namespace Talmud.CrownOfTorahUse
open Catalog

def paragraph4 : List String := ["ר'", "טרפון", "אשכחיה", "ההוא", "גברא", "בזמן", "שהוקפלו", "המקצועות", "דקאכיל", "אחתיה", "בשקא", "ושקליה", "ואמטייה", "למשדיה", "בנהרא", "אמר", "לו", "אוי", "לו", "לטרפון", "שזה", "הורגו", "שמע", "ההוא", "גברא", "שבקיה", "וערק", "אמר", "רבי", "אבהו", "משום", "ר'", "חנניה", "בן", "גמליאל", "כל", "ימיו", "של", "אותו", "צדיק", "היה", "מצטער", "על", "דבר", "זה", "אמר", "אוי", "לי", "שנשתמשתי", "בכתרה", "של", "תורה"]
def paragraph5 : List String := ["ואמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "כל", "המשתמש", "בכתרה", "של", "תורה", "נעקר", "מן", "העולם", "קל", "וחומר", "ומה", "בלשצר", "שנשתמש", "בכלי", "קודש", "שנעשו", "כלי", "חול", "שנאמר", "(יחזקאל", "ז,", "כב)", "ובאו", "בה", "פריצים", "וחיללוה", "כיון", "שפרצום", "נעשו", "חול", "נעקר", "מן", "העולם", "דכתיב", "(דניאל", "ה,", "ל)", "בה", "בליליא", "קטיל", "בלשצר", "המשתמש", "בכתרה", "של", "תורה", "שהוא", "חי", "וקיים", "לעולם", "על", "אחת", "כמה", "וכמה"]

def words : List String := paragraph4 ++ paragraph5
abbrev source (p : Person) : Option Person := if p = «rabbi-abahu» then some «rabbi-hananiah-b-gamaliel» else if p = «rabbah-bar-bar-chanah» then some «rabbi-yochanan-b-napacha» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 1).take 1 = ["טרפון"]) else
  if p = «rabbi-abahu» then decide ((words.drop 29).take 1 = ["אבהו"]) else
  if p = «rabbi-hananiah-b-gamaliel» then decide ((words.drop 32).take 3 = ["חנניה", "בן", "גמליאל"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 53).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 59).take 1 = ["יוחנן"]) else
  if p = «belshatzar» then decide ((words.drop 71).take 1 = ["בלשצר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hananiah-b-gamaliel» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «belshatzar» = true ∧
     (words.drop 35).take 10 = ["כל", "ימיו", "של", "אותו", "צדיק", "היה", "מצטער", "על", "דבר", "זה"]) ∧
    (source «rabbi-abahu» = some «rabbi-hananiah-b-gamaliel») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hananiah-b-gamaliel» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «belshatzar» = true ∧
     (words.drop 60).take 8 = ["כל", "המשתמש", "בכתרה", "של", "תורה", "נעקר", "מן", "העולם"]) ∧
    (source «rabbah-bar-bar-chanah» = some «rabbi-yochanan-b-napacha» ∧ source «rabbah-bar-bar-chanah» ≠ source «rabbi-abahu») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CrownOfTorahUse
