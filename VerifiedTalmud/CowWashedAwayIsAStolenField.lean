import VerifiedTalmud.Catalog
/-! 117b:21–22. The first flag marks the view of Rabbi Elazar, who makes a robber replace even a stolen field. The second marks that land was stolen. A cow is movable, so on either view the robber should replace it, yet the baraita has the Rabbis exempt him. The flags mark Rabbi Elazar’s view and that a field was stolen. Rav Pappa sets the case where the robber took a field together with the cow; for land the Rabbis exempt him, while Rabbi Elazar makes him replace it. -/
namespace Talmud.CowWashedAwayIsAStolenField
open Catalog

def paragraph21 : List String := ["והדתניא", "הגוזל", "את", "הפרה", "ושטפה", "נהר", "חייב", "להעמיד", "לו", "פרה", "דברי", "ר'", "אלעזר", "וחכמים", "אומרים", "אומר", "לו", "הרי", "שלך", "לפניך", "התם", "במאי", "קמיפלגי"]
def paragraph22 : List String := ["אמר", "רב", "פפא", "התם", "במאי", "עסקינן", "כגון", "שגזל", "שדה", "מחבירו", "והיתה"]

def words : List String := paragraph21 ++ paragraph22
abbrev mustReplace (elazarView landStolen : Bool) : Bool := elazarView || !landStolen
abbrev resolves (p : Person) (fieldAlsoStolen : Bool) : Bool := decide (p = «rav-pappa») && fieldAlsoStolen

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 23).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 1).take 5 = ["הגוזל", "את", "הפרה", "ושטפה", "נהר"]) ∧
    (mustReplace e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 23).take 10 = ["אמר", "רב", "פפא", "התם", "במאי", "עסקינן", "כגון", "שגזל", "שדה", "מחבירו"]) ∧
    ((mustReplace e true = true ↔ e = true) ∧ resolves «rav-pappa» true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.CowWashedAwayIsAStolenField
