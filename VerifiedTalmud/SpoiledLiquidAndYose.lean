import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 18a:5–6. A true flag marks complete nullification inside the animal, since it has become a spoiled liquid. A true flag marks food as against vessels. Rabba bar bar Ḥana reports Reish Lakish’s explanation of Rabbi Yose’s source. -/
namespace Talmud.SpoiledLiquidAndYose
open Catalog

def paragraph5 : List String := ["רב", "אשי", "אמר", "לעולם", "בטלו", "במעיה", "לגמרי", "משום", "דהוה", "ליה", "משקה", "סרוח"]
def paragraph6 : List String := ["ר'", "יוסי", "ורבי", "שמעון", "אומרים", "לאוכלין", "טמאין", "לכלים", "טהורים", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "ריש", "לקיש", "רבי", "יוסי", "בשיטת", "ר\"ע", "רבו", "אמרה", "דדריש", "יטמא", "יטמא"]

def words : List String := paragraph5 ++ paragraph6
abbrev impure (nullified : Bool) := !nullified
abbrev conveys (toFood : Bool) := toFood

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 1 = ["אשי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 29).take 3 = ["רבי", "יוסי", "בשיטת"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 14).take 2 = ["ורבי", "שמעון"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 22).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 27).take 2 = ["ריש", "לקיש"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((paragraph6.drop 20).take 2 = ["ר\"ע", "רבו"]) else
  false

theorem textualCase (n : Bool) :
    (participant «rabbi-akiva» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 8 = ["בטלו", "במעיה", "לגמרי", "משום", "דהוה", "ליה", "משקה", "סרוח"]) ∧
    (impure n = false ↔ n = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (f : Bool) :
    (participant «rabbi-akiva» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 17).take 4 = ["לאוכלין", "טמאין", "לכלים", "טהורים"]) ∧
    (conveys f = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SpoiledLiquidAndYose
