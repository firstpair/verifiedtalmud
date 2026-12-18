import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 56b:1–3. The three tanna’im forbid it; Rabbi Meir, named in the next paragraph, permits it. Rabbi Shimon is taken as bar Yoḥai. The number counts the matters stipulated; the flag marks acceptance of retroactive clarification. -/
namespace Talmud.NoRetroactiveClarification
open Catalog

def paragraph1 : List String := ["רבי", "יהודה", "ורבי", "יוסי", "ורבי", "שמעון", "אוסרין", "אלמא", "אין", "ברירה"]
def paragraph2 : List String := ["ממאי", "דילמא", "שאני", "התם", "כדקתני", "טעמא", "אמרו", "לו", "לר'", "מאיר", "אי", "אתה", "מודה", "שמא", "יבקע", "הנוד", "ונמצא", "שותה", "טבלים", "למפרע", "ואמר", "להם", "לכשיבקע"]
def paragraph3 : List String := ["אלא", "מדתני", "איו", "דתני", "איו", "ר'", "יהודה", "אומר", "אין", "אדם", "מתנה", "על", "שני", "דברים", "כאחד"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev prohibits (sage : Person) : Bool := decide (sage = «rabbi-yehudah-b-ilai» ∨ sage = «rabbi-yose-b-chalafta» ∨ sage = «shimon-bar-yochai»)
abbrev validStipulation (matters : Nat) (bereira : Bool) : Bool := decide (matters ≤ 1) || bereira

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 3).take 1 = ["יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 1 = ["שמעון"]) else
  if p = «rabbi-meir» then decide ((words.drop 19).take 1 = ["מאיר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ayo-eruv» then decide ((paragraph3.drop 1).take 2 = ["מדתני", "איו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 10 = ["רבי", "יהודה", "ורבי", "יוסי", "ורבי", "שמעון", "אוסרין", "אלמא", "אין", "ברירה"]) ∧
    (prohibits «rabbi-yehudah-b-ilai» = true ∧ prohibits «rabbi-yose-b-chalafta» = true ∧ prohibits «shimon-bar-yochai» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «ayo-eruv» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 41).take 7 = ["אין", "אדם", "מתנה", "על", "שני", "דברים", "כאחד"]) ∧
    (validStipulation 2 false = false ∧ validStipulation 1 false = true ∧ validStipulation 2 true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoRetroactiveClarification
