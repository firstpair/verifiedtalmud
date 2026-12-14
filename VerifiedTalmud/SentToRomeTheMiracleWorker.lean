import VerifiedTalmud.Catalog
/-! 17b:1. Step 0 is the first envoy, step 1 his companion; the flag says the envoy is accustomed to miracles. Rabbi Shimon ben Yoḥai went because miracles were familiar to him. His companion, written ר"א בר ר' יוסי, is taken to be Rabbi Elazar son of Rabbi Yosei: the English reads Elazar, and 17b:7 spells out רבי אלעזר בר רבי יוסי as the one who saw the Curtain in Rome. The companion is the second step whatever the miracle flag: Rabbi Elazar son of Rabbi Yosei. -/
namespace Talmud.SentToRomeTheMiracleWorker
open Catalog

def words : List String := ["ילך", "ר'", "שמעון", "בן", "יוחאי", "שהוא", "מלומד", "בנסים", "ואחריו", "מי", "ילך", "ר\"א", "בר", "ר'", "יוסי"]

abbrev sent (step : Nat) (miracles : Bool) : Person := if step = 0 && miracles then «shimon-bar-yochai» else «rabbi-elazar-b-yose»

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 4 = ["ר'", "שמעון", "בן", "יוחאי"]) else
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 11).take 4 = ["ר\"א", "בר", "ר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 5).take 3 = ["שהוא", "מלומד", "בנסים"]) ∧
    (sent 0 true = «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 8).take 3 = ["ואחריו", "מי", "ילך"]) ∧
    (sent 1 m = «rabbi-elazar-b-yose») := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SentToRomeTheMiracleWorker
