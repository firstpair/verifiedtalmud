import VerifiedTalmud.Catalog
/-! 46a:1–2. By generalization and detail, since the verses are distant, the Rabbis add the idol worshipper, who resembles the blasphemer; the flags mark a blasphemer, an idol worshipper and whether the verses are distant. Rabbi Eliezer reads amplification and restriction: near verses would include only idol worship, and since they are distant they include all who are stoned; the flags mark idol worship, another stoning offence and distance. Rabbi Eliezer is taken as Rabbi Eliezer ben Hyrcanus, who disputes the hanging in the mishna. -/
namespace Talmud.RabbiEliezerAmplifiesTheHanged
open Catalog

def paragraph1 : List String := ["השתא", "דמרחקי", "מהדדי", "אהני", "לרבויי", "עבודת", "כוכבים", "דדמי", "ליה", "בכל", "מילי"]
def paragraph2 : List String := ["ור'", "אליעזר", "דריש", "ריבויי", "ומיעוטי", "והומת", "ותלית", "רבוי", "כי", "קללת", "מיעוט", "אי", "הוו", "מקרבי", "להדדי", "לא", "הוו", "מרבינן", "אלא", "עבודת", "כוכבי'", "דדמי", "לה", "בכל", "מילי", "השתא", "דמרחקי", "מהדדי", "אהני", "לרבויי", "שאר", "הנסקלין:"]

def words : List String := paragraph1 ++ paragraph2
abbrev hungRabbis (blasphemer idol distant : Bool) : Bool := blasphemer || (idol && distant)
abbrev hungEliezer (idol otherStoned distant : Bool) : Bool := idol || (otherStoned && distant)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 12).take 1 = ["אליעזר"]) else
  false

theorem textualCase (i d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 4 = ["אהני", "לרבויי", "עבודת", "כוכבים"]) ∧
    (hungRabbis false true true = true ∧ hungRabbis false true false = false ∧ hungRabbis true i d = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases d <;> decide

theorem consequence (o d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 39).take 3 = ["אהני", "לרבויי", "שאר"]) ∧
    (hungEliezer false true true = true ∧ hungEliezer false true false = false ∧ hungEliezer true o d = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

end Talmud.RabbiEliezerAmplifiesTheHanged
