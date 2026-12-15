import VerifiedTalmud.Catalog
/-! 16b:4. The number counts the donkeys, the flag that they were laden. Ten laden donkeys. Rabbi Binyamin bar Yefet in the name of Rabbi Elazar: aged wine, which pleases the elderly. Rabbi Elazar is the Amora Rabbi Elazar ben Pedat. -/
namespace Talmud.TenDonkeysOfOldWine
open Catalog

def words : List String := ["(בראשית", "מה,", "כג)", "ולאביו", "שלח", "כזאת", "עשרה", "חמורים", "נושאים", "מטוב", "מצרים", "מאי", "מטוב", "מצרים", "אמר", "ר'", "בנימין", "בר", "יפת", "אמר", "רבי", "אלעזר", "שלח", "לו", "יין", "[ישן]", "שדעת", "זקנים", "נוחה", "הימנו"]

abbrev donkeysSent (n : Nat) (laden : Bool) : Nat := if laden then n else 0
abbrev oldWine (sentOld pleasesElders : Bool) : Bool := sentOld && pleasesElders

def inPassage (p : Person) : Bool :=
  if p = «rebbi-benjamin-bar-jephet» then decide ((words.drop 16).take 1 = ["בנימין"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 21).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-benjamin-bar-jephet» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 5 = ["ולאביו", "שלח", "כזאת", "עשרה", "חמורים"]) ∧
    (donkeysSent 10 true = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-benjamin-bar-jephet» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 26).take 4 = ["שדעת", "זקנים", "נוחה", "הימנו"]) ∧
    (oldWine true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenDonkeysOfOldWine
