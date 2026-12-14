import VerifiedTalmud.Catalog
/-! 22a:13–16. Count the hole’s capacity in quarter-logs. Rav Pappa: if it holds a quarter-log, needles and hooks may be immersed in it, since it comes from the valid mikveh. The first flag marks flowing water, the second the water of a valid mikveh. Rabbi Yirmeya in Reish Lakish’s name: mikveh water is fit for the Basin. -/
namespace Talmud.DrilledHoleAndMikvehWater
open Catalog

def paragraph13 : List String := ["אמר", "רב", "פפא", "אם", "קדח", "בו", "רביעית", "מטבילין", "בו", "מחטין", "וצינוריות", "הואיל", "ומהכשירא", "דמקוה", "אתיא"]
def paragraph14 : List String := ["א\"ר", "ירמיה", "אמר", "ריש", "לקיש", "מי", "מקוה", "כשירים", "למי", "כיור"]
def paragraph15 : List String := ["למימרא", "דלא", "מים", "חיים", "נינהו", "והתניא", "(ויקרא", "א,", "ט)", "במים", "ולא", "ביין", "במים", "ולא", "במזוג", "במים", "לרבות", "שאר", "מים", "וק\"ו", "למי", "כיור", "מאי", "ק\"ו", "למי", "כיור", "לאו", "דמים", "חיים", "נינהו"]
def paragraph16 : List String := ["לא", "(לקדוש)", "דקדיש", "וקדישי", "מעליותא", "היא", "והא", "תנא", "רבי", "שמואל", "מים", "שאין", "להם", "שם", "לווי"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev holeValid (quarterLogs : Nat) : Bool := decide (quarterLogs ≥ 1)
abbrev fitForBasin (flowing validMikveh : Bool) := flowing || validMikveh

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["אמר", "רב", "פפא", "אם"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 15).take 2 = ["א\"ר", "ירמיה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 17).take 3 = ["אמר", "ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 7 = ["אם", "קדח", "בו", "רביעית", "מטבילין", "בו", "מחטין"]) ∧
    (holeValid 1 = true ∧ holeValid 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 20).take 5 = ["מי", "מקוה", "כשירים", "למי", "כיור"]) ∧
    (fitForBasin false true = true ∧ fitForBasin f true = true ∧ fitForBasin false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DrilledHoleAndMikvehWater
