import VerifiedTalmud.Catalog
/-! 68a:9. The baraita compares the bull and goat burned on Yom Kippur with the red heifer: both are outside the three camps. The first flag is east of Jerusalem; the second outside the three camps. ור"ש is the mishna’s Rabbi Shimon, taken to be Rabbi Shimon bar Yoḥai; the baraita’s ר"א is left unnamed, since it could be Eliezer or Elazar. As the red heifer is east of Jerusalem, so these too are burned east of Jerusalem, outside the three camps. -/
namespace Talmud.BurnedOutsideThreeCamps
open Catalog

def words : List String := ["ור\"ש", "האי", "מחוץ", "למחנה", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדתניא", "ר\"א", "אומר", "נאמר", "כאן", "מחוץ", "למחנה", "ונאמר", "להלן", "(במדבר", "יט,", "ג)", "מחוץ", "למחנה", "מה", "כאן", "חוץ", "לשלש", "מחנות", "אף", "להלן", "חוץ", "לג'", "מחנות", "ומה", "להלן", "במזרחה", "של", "ירושלים", "אף", "כאן", "במזרחה", "של", "ירושלים"]

abbrev burnedRightly (eastOfJerusalem outsideThreeCamps : Bool) := eastOfJerusalem && outsideThreeCamps

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 10 = ["מה", "כאן", "חוץ", "לשלש", "מחנות", "אף", "להלן", "חוץ", "לג'", "מחנות"]) ∧
    (burnedRightly e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 38).take 5 = ["אף", "כאן", "במזרחה", "של", "ירושלים"]) ∧
    (burnedRightly e true = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BurnedOutsideThreeCamps
