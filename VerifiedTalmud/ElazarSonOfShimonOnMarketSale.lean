import VerifiedTalmud.Catalog
/-! 33b:1–2. The flags mark a disqualified consecrated animal and a firstborn. Only disqualified consecrated animals, strong enough to transfer their redemption, retain it, not a firstborn. The flags mark a disqualified consecrated animal and a profit to the Temple. The sale is allowed because it brings the Temple a profit. -/
namespace Talmud.ElazarSonOfShimonOnMarketSale
open Catalog

def paragraph1 : List String := ["ולוקמה", "כולה", "כר'", "אלעזר", "ברבי", "שמעון", "דילמא", "עד", "כאן", "לא", "קאמר", "ר'", "אלעזר", "בר'", "שמעון", "התם", "אלא", "פסולי", "המוקדשין", "דאלימי", "למיתפס", "פדיונו", "אבל", "בכור", "דלא", "אלים", "למיתפס", "פדיונו", "לא"]
def paragraph2 : List String := ["ור'", "אלעזר", "ברבי", "שמעון", "לית", "ליה", "כל", "פסולי", "המוקדשין", "נמכרין", "באיטליז", "ונשקלין", "בליטרא", "אלמא", "דכיון", "דאיכא", "רווחא", "להקדש", "שרי", "לה"]

def words : List String := paragraph1 ++ paragraph2
abbrev sanctityHeld (disqualified firstborn : Bool) : Bool := disqualified && !firstborn
abbrev soldInMarket (disqualified profitToTemple : Bool) : Bool := disqualified && profitToTemple

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 3).take 3 = ["אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase (d f : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 17).take 5 = ["פסולי", "המוקדשין", "דאלימי", "למיתפס", "פדיונו"]) ∧
    (sanctityHeld d f = true → f = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

theorem consequence (d p : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 35).take 5 = ["כל", "פסולי", "המוקדשין", "נמכרין", "באיטליז"]) ∧
    (soldInMarket d p = true → p = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

end Talmud.ElazarSonOfShimonOnMarketSale
