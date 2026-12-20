import VerifiedTalmud.Catalog
/-! 3a:14, 3a:17. Model either divider as physically present but legally ineffective inside this oven. The impurity reaches the opposite part just as it reaches the part containing the carcass. The Sages distinguish the tent setting, where division works, from the earthenware vessel. Compare an item across the partition with an item on the same side. -/
namespace Talmud.WhatPartitionsAnOven
open Catalog

def paragraph14 : List String := ["דתנן", "תנור", "שחצצו", "בנסרים", "או", "ביריעות", "ונמצא", "שרץ", "במקום", "אחד", "הכל", "טמא"]
def paragraph17 : List String := ["אמרו", "לו", "לא"]
def context3ap16 : List String := ["אמר", "רבי", "אליעזר", "קל", "וחומר", "אם", "הציל", "במת", "החמור", "לא", "תציל", "בכלי", "חרס", "הקל"]
def context3ap13 : List String := ["ושני", "עשו", "חולין", "אצל", "קדשים", "כמחיצה", "אצל", "תנור", "מה", "מחיצה", "אצל", "תנור", "לא", "מהניא", "לה", "כלל", "אף", "חולין", "אצל", "קדשים", "לא", "מהניא", "ליה", "כלל"]
def context3bp1 : List String := ["אם", "הציל", "במת", "חמור", "שכן", "חלוקה", "באוהלין", "תציל", "בכלי", "חרש", "הקל", "שאין", "חלוקין", "באוהלין"]
def words : List String := paragraph14 ++ paragraph17

def reaches (sameSide barrier divides : Bool) := sameSide || !(barrier && divides)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context3ap16.drop 1).take 2 = ["רבי", "אליעזר"]) else
  false

theorem woodOrCloth (side b : Bool) :
    ((context3ap13.drop 5).take 3 = ["כמחיצה", "אצל", "תנור"] ∧
     (words.drop 2).take 4 = ["שחצצו", "בנסרים", "או", "ביריעות"] ∧
     (words.drop 10).take 2 = ["הכל", "טמא"]) ∧
    (reaches side b false = true ∧ (reaches side b true ≠ reaches side b false ↔ side = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases side <;> cases b <;> decide

theorem answerToTheInference (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context3bp1.drop 4).take 3 = ["שכן", "חלוקה", "באוהלין"] ∧
     (context3bp1.drop 11).take 3 = ["שאין", "חלוקין", "באוהלין"] ∧
     (words.drop 12).take 3 = ["אמרו", "לו", "לא"]) ∧
    (reaches s true true ≠ reaches s true false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhatPartitionsAnOven
