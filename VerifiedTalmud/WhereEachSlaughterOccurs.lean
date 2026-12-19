import VerifiedTalmud.Catalog
import VerifiedTalmud.PendingSprinklingAndPendingRedemption
/-! 76b:1. Ravin reports Rabbi Yoḥanan’s unblemished animal slaughtered inside for the wrong owner. Reish Lakish takes a blemished one outside. Assume the remaining conditions of each explanation. Rabbi Elazar asks why slaughter should suffice without redemption. Apply Rabbi Shimon’s rule in the Reish Lakish branch. With no actual redemption, readiness is decisive. -/
namespace Talmud.WhereEachSlaughterOccurs
open Catalog

def words : List String := ["וריש", "לקיש", "אמר", "בשוחט", "בעלי", "מומין", "בחוץ"]

def context76ap20 : List String := ["כי", "אתא", "רבין", "אמר", "רבי", "יוחנן", "בשוחט", "תמימים", "בפנים", "שלא", "לשם", "בעלים"]
def context76bp1 : List String := ["וריש", "לקיש", "אמר", "בשוחט", "בעלי", "מומין", "בחוץ"]
def context76bp2 : List String := ["תהי", "בה", "רבי", "אלעזר", "לר'", "יוחנן", "שחיטה", "מתרת", "והלא", "זריקה", "מתרת"]
def context76bp4 : List String := ["אישתמיטתיה", "הא", "דרבי", "שמעון", "כל", "העומד", "לזרוק", "כזרוק", "דמי", "וכל", "העומד", "לפדות", "כפדוי", "דמי"]
def context76bp3 : List String := ["לריש", "לקיש", "שחיטה", "מתרת", "והלא", "פדייה", "מתרת"]
def setting (blemished inside : Bool) := blemished != inside
def pending (redeemed ready : Bool) := PendingSprinklingAndPendingRedemption.treatedDone redeemed ready
def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((context76ap20.drop 0).take 3 = ["כי", "אתא", "רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context76ap20.drop 3).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context76bp1.drop 0).take 3 = ["וריש", "לקיש", "אמר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context76bp2.drop 0).take 4 = ["תהי", "בה", "רבי", "אלעזר"]) else
  if p = «shimon-bar-yochai» then decide ((context76bp4.drop 1).take 3 = ["הא", "דרבי", "שמעון"]) else
  false

theorem textualCase (blem inside : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 7 = ["וריש", "לקיש", "אמר", "בשוחט", "בעלי", "מומין", "בחוץ"]) ∧
    (setting blem inside = true ↔ blem ≠ inside) := by
  refine ⟨by decide, ?_⟩
  cases blem <;> cases inside <;> decide

theorem consequence (ready : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 4 = ["בשוחט", "בעלי", "מומין", "בחוץ"]) ∧
    (((context76bp3.drop 4).take 3 = ["והלא", "פדייה", "מתרת"]) ∧ (pending false ready = ready)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases ready <;> decide

end Talmud.WhereEachSlaughterOccurs
