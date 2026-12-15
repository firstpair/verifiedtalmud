import VerifiedTalmud.Catalog
/-! 74b:1–2. Code 2 is a valid bill, 1 a doubtful one. The Sages: it is a bill and not a bill; Rabbi: such a document is a bill. For Rav Yehuda, who says they disagree about “on condition”, the baraita states the case “from today and after death” to show the strength of Rabbi’s view: even there he validates the bill. -/
namespace Talmud.FromTodayAndAfterDeath
open Catalog

def paragraph1 : List String := ["והתניא", "מהיום", "ולאחר", "מיתה", "גט", "ואינו", "גט", "דברי", "חכמים", "רבי", "אומר", "כזה", "גט"]
def paragraph2 : List String := ["ולרב", "יהודה", "דאמר", "בעל", "מנת", "פליגי", "אדמיפלגי", "במהיום", "ולאחר", "מיתה", "ליפלגי", "בעל", "מנת", "להודיעך", "כחו", "דרבי"]

def words : List String := paragraph1 ++ paragraph2
abbrev validity (p : Person) : Nat := if p = «rabi» then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 2 = ["רבי", "אומר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 2 = ["ולרב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 9).take 4 = ["רבי", "אומר", "כזה", "גט"]) ∧
    (validity «rabi» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 26).take 3 = ["להודיעך", "כחו", "דרבי"]) ∧
    (validity «rabi» = 2 ∧ validity «rav-yehudah-b-yechezkel» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromTodayAndAfterDeath
