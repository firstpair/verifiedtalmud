import VerifiedTalmud.Catalog
/-! 46b:7–8. Start with the order transmitted by Rav Naḥman. Assume the pending claim is the only possible source of depreciation and measure prices in common units. Hold the unaffected price fixed. The extra recovery must cover the entire shortfall. -/
namespace Talmud.NehardeaHearingOrder
open Catalog

def paragraph7 : List String := ["אלא", "קרא", "לכדר\"נ", "אמר", "רבה", "בר", "אבוה", "דאמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "מניין", "שאין", "נזקקין", "אלא", "לתובע", "תחלה", "שנאמר", "מי", "בעל", "דברים", "יגש", "אליהם", "יגיש", "דבריו", "אליהם"]
def paragraph8 : List String := ["אמרי", "נהרדעי", "פעמים", "שנזקקין", "לנתבע", "תחלה", "והיכי", "דמי", "דקא", "זילי", "נכסיה:"]

def words : List String := paragraph7 ++ paragraph8
def defendantFirst (normal current : Nat) := current < normal

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 9).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 4).take 1 = ["רבה"]) else
  false

theorem textualCase (normal current : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 14).take 6 = ["מניין", "שאין", "נזקקין", "אלא", "לתובע", "תחלה"] ∧
     (words.drop 31).take 4 = ["פעמים", "שנזקקין", "לנתבע", "תחלה"]) ∧
    (defendantFirst normal current ↔ 0 < normal-current) := by
  refine ⟨by decide, ?_⟩
  unfold defendantFirst
  omega

theorem consequence (normal current recovery : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 37).take 3 = ["דקא", "זילי", "נכסיה:"]) ∧
    (¬ defendantFirst normal (current+recovery) ↔ normal-current ≤ recovery) := by
  refine ⟨by decide, ?_⟩
  unfold defendantFirst
  omega

end Talmud.NehardeaHearingOrder
