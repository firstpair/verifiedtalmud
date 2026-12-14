import VerifiedTalmud.Catalog
/-! 58b:18–19. The flags mark a slap and a Jewish victim; such a slap is as if against the Divine Presence. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. The first flag marks raising one’s hand against another, the second striking him; the verse says “why would you strike,” not “why did you strike.” -/
namespace Talmud.SlapAndRaisedHand
open Catalog

def paragraph18 : List String := ["וא\"ר", "חנינא", "הסוטר", "לועו", "של", "ישראל", "כאילו", "סוטר", "לועו", "של", "שכינה", "שנאמר", "(משלי", "כ,", "כה)", "מוקש", "אדם", "ילע", "קודש:"]
def paragraph19 : List String := ["מגביה", "עבדו", "שבת", "סימן:", "אמר", "ריש", "לקיש", "המגביה", "ידו", "על", "חבירו", "אע\"פ", "שלא", "הכהו", "נקרא", "רשע", "שנאמר", "(שמות", "ב,", "יג)", "ויאמר", "לרשע", "למה", "תכה", "רעך", "למה", "הכית", "לא", "נאמר", "אלא", "למה", "תכה", "אף", "על", "פי", "שלא", "הכהו", "נקרא", "רשע"]

def words : List String := paragraph18 ++ paragraph19
abbrev affrontsShekhina (slapped victimIsJew : Bool) := slapped && victimIsJew
abbrev calledWicked (raisedHand struck : Bool) := raisedHand || struck

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 1).take 2 = ["חנינא", "הסוטר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 24).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 9 = ["הסוטר", "לועו", "של", "ישראל", "כאילו", "סוטר", "לועו", "של", "שכינה"]) ∧
    (affrontsShekhina true true = true ∧ affrontsShekhina false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 9 = ["המגביה", "ידו", "על", "חבירו", "אע\"פ", "שלא", "הכהו", "נקרא", "רשע"]) ∧
    (calledWicked true false = true ∧ calledWicked false false = false ∧ calledWicked r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SlapAndRaisedHand
