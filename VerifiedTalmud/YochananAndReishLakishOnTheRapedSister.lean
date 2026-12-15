import VerifiedTalmud.Catalog
/-! 34b:8. The first flag marks that he was forewarned, the second that he is flogged. Since when he is forewarned he is exempt from the fine, he is exempt from it when not forewarned as well. The first flag marks the case without forewarning, the second that he pays the fine. Rabbi Yoḥanan sets the mishna as the Rabbis’ view, where without forewarning he pays. -/
namespace Talmud.YochananAndReishLakishOnTheRapedSister
open Catalog

def words : List String := ["בשלמא", "ר'", "יוחנן", "לא", "אמר", "כריש", "לקיש", "דקא", "מוקים", "לה", "כרבנן", "אלא", "ריש", "לקיש", "מ\"ט", "לא", "אמר", "כר'", "יוחנן", "אמר", "לך", "כיון", "דאילו", "אתרו", "ביה", "פטור", "כי", "לא", "אתרו", "ביה", "נמי", "פטור"]

abbrev exempt (forewarnedCase flogged : Bool) : Bool := forewarnedCase || flogged
abbrev followsRabbis (unforewarned : Bool) (pays : Bool) : Bool := unforewarned && pays

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 1 = ["לקיש"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 21).take 11 = ["כיון", "דאילו", "אתרו", "ביה", "פטור", "כי", "לא", "אתרו", "ביה", "נמי", "פטור"]) ∧
    (exempt true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (u p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 8 = ["לא", "אמר", "כריש", "לקיש", "דקא", "מוקים", "לה", "כרבנן"]) ∧
    (followsRabbis u p = true ↔ u = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases p <;> decide

end Talmud.YochananAndReishLakishOnTheRapedSister
