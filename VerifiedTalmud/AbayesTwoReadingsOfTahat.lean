import VerifiedTalmud.Catalog
/-! 26b:6–11. Record substitution and effective redemption respectively. Assume an eligible object for the relevant operation. Use the association reading for the opening substitution case and the redemption reading for maintenance property. -/
namespace Talmud.AbayesTwoReadingsOfTahat
open Catalog

def paragraph6 : List String := ["מתני׳", "הרי", "זו", "תחת", "זו", "תמורת", "זו", "חליפת", "זו", "הרי", "זו", "תמורה", "זו", "מחוללת", "על", "זו", "אין", "זו", "תמורה"]
def paragraph7 : List String := ["ואם", "היה", "הקדש", "בעל", "מום", "יוצא", "לחולין", "וצריך", "לעשות", "דמים"]
def paragraph8 : List String := ["גמ׳", "למימרא", "דתחת", "לישנא", "דאתפוסי", "הוא", "ורמינהו", "קדשי", "בדק", "הבית", "אמר", "חליפת", "זו", "תמורת", "זו", "לא", "אמר", "כלום"]
def paragraph9 : List String := ["תחת", "זו", "מחוללת", "על", "זו", "דבריו", "קיימין"]
def paragraph10 : List String := ["ואי", "סלקא", "דעתך", "לישנא", "דאיתפוסי", "היא", "מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא"]
def paragraph11 : List String := ["אמר", "אביי", "תחת", "משכחת", "לה", "לישנא", "דאיתפוסי", "ולישנא", "דאחולי", "לישנא", "דאתפוסי", "דכתיב"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev effect (maintenance redemption : Bool) := if redemption then (false,true) else (!maintenance,false)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 67).take 1 = ["אביי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 11 = ["הרי", "זו", "תחת", "זו", "תמורת", "זו", "חליפת", "זו", "הרי", "זו", "תמורה"] ∧
     (words.drop 36).take 11 = ["קדשי", "בדק", "הבית", "אמר", "חליפת", "זו", "תמורת", "זו", "לא", "אמר", "כלום"]) ∧
    (effect m false = (false,false) ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 47).take 7 = ["תחת", "זו", "מחוללת", "על", "זו", "דבריו", "קיימין"] ∧
     (words.drop 66).take 9 = ["אמר", "אביי", "תחת", "משכחת", "לה", "לישנא", "דאיתפוסי", "ולישנא", "דאחולי"]) ∧
    (effect false false = (true,false) ∧ effect true true = (false,true) ∧ effect true false ≠ effect true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayesTwoReadingsOfTahat
