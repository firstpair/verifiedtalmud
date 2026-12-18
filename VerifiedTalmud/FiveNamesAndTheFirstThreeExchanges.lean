import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 43a:22–24. Follow the passage’s order and the existing local Yeshu attribution. Count both written names and distinct catalog entries. Check the actual prefixed spellings. The first changes from מתאי in the list to מתי after the prefix. Do not treat ordinary occurrences of these words as names elsewhere. -/
namespace Talmud.FiveNamesAndTheFirstThreeExchanges
open Catalog

def paragraph22 : List String := ["ת\"ר", "חמשה", "תלמידים", "היו", "לו", "לישו", "מתאי", "נקאי", "נצר", "ובוני", "ותודה", "אתיוהו", "למתי", "אמר", "להו", "מתי", "יהרג", "הכתיב", "(תהלים", "מב,", "ג)", "מתי", "אבוא", "ואראה", "פני", "אלהים", "אמרו", "לו", "אין", "מתי", "יהרג", "דכתיב", "(שם", "מא,", "ו)", "מתי", "ימות", "ואבד", "שמו"]
def paragraph23 : List String := ["אתיוהו", "לנקאי", "אמר", "להו", "נקאי", "יהרג", "הכתיב", "(שמות", "כג,", "ז)", "ונקי", "וצדיק", "אל", "תהרוג", "אמרו", "לו", "אין", "נקאי", "יהרג", "דכתיב", "(תהלים", "י,", "ח)", "במסתרים", "יהרג", "נקי"]
def paragraph24 : List String := ["אתיוהו", "לנצר", "אמר", "נצר", "יהרג", "הכתיב", "(ישעיה", "יא,", "א)", "ונצר", "משרשיו", "יפרה", "אמרו", "לו", "אין", "נצר", "יהרג", "דכתיב", "(שם", "יד,", "יט)", "ואתה", "השלכת", "מקברך", "כנצר", "נתעב"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev listed := [«mattai-sanhedrin»,«nakai-sanhedrin»,«netzer-sanhedrin»,«buni»,«toda-sanhedrin»]
abbrev roster := (paragraph22.drop 6).take 5
abbrev summoned := [paragraph22[12]?,paragraph23[1]?,paragraph24[1]?]

def inPassage (p : Person) : Bool :=
  if p = «yeshu-b-pandera» then decide ((words.drop 5).take 1 = ["לישו"]) else
  if p = «mattai-sanhedrin» then decide ((words.drop 6).take 1 = ["מתאי"]) else
  if p = «nakai-sanhedrin» then decide ((words.drop 7).take 1 = ["נקאי"]) else
  if p = «netzer-sanhedrin» then decide ((words.drop 8).take 1 = ["נצר"]) else
  if p = «buni» then decide ((words.drop 9).take 1 = ["ובוני"]) else
  if p = «toda-sanhedrin» then decide ((words.drop 10).take 1 = ["ותודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((paragraph24.drop 6).take 1 = ["(ישעיה"]) else
  false

theorem textualCase  :
    (participant «isaiah» = true) ∧
    ((inPassage «yeshu-b-pandera» = true ∧
     inPassage «mattai-sanhedrin» = true ∧
     inPassage «nakai-sanhedrin» = true ∧
     inPassage «netzer-sanhedrin» = true ∧
     inPassage «buni» = true ∧
     inPassage «toda-sanhedrin» = true ∧
     (words.drop 1).take 5 = ["חמשה", "תלמידים", "היו", "לו", "לישו"] ∧
     (words.drop 6).take 5 = ["מתאי", "נקאי", "נצר", "ובוני", "ותודה"]) ∧
    (roster.length = 5 ∧ listed.length = roster.length ∧ listed.Nodup ∧ «yeshu-b-pandera» ∉ listed)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «isaiah» = true) ∧
    ((inPassage «yeshu-b-pandera» = true ∧
     inPassage «mattai-sanhedrin» = true ∧
     inPassage «nakai-sanhedrin» = true ∧
     inPassage «netzer-sanhedrin» = true ∧
     inPassage «buni» = true ∧
     inPassage «toda-sanhedrin» = true ∧
     (words.drop 11).take 2 = ["אתיוהו", "למתי"] ∧
     (words.drop 39).take 2 = ["אתיוהו", "לנקאי"] ∧
     (words.drop 65).take 2 = ["אתיוהו", "לנצר"]) ∧
    (roster.take 3 = ["מתאי","נקאי","נצר"] ∧ summoned = [some "למתי",some "לנקאי",some "לנצר"])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveNamesAndTheFirstThreeExchanges
