import VerifiedTalmud.Catalog
/-! 45b:3–4. The flags mark animals that leave at Passover and return with the rains. Rabbi answered on the view of Rabbi Shimon, which he does not hold; ר"ש in this baraita context is taken to be Rabbi Shimon bar Yoḥai. The first flag marks leaving at Passover, the second returning with the rains. Rabbi asked them to agree such animals are domestic; the Rabbis said they are wild. -/
namespace Talmud.DomesticOrWildByPassoverPasture
open Catalog

def paragraph3 : List String := ["איבעית", "אימא", "הני", "נמי", "כגרוגרות", "וצימוקין", "דמיין", "ואי", "בעית", "אימא", "לדבריו", "דר\"ש", "קאמר", "ליה", "וליה", "לא", "סבירא", "ליה"]
def paragraph4 : List String := ["ואיבעית", "אימא", "לדבריהם", "דרבנן", "קאמר", "להו", "לדידי", "לית", "לי", "מוקצה", "כלל", "לדידכו", "אודו", "לי", "מיהת", "דהיכא", "דיוצאות", "בפסח", "ונכנסות", "ברביעה", "דבייתות", "נינהו", "ורבנן", "אמרו", "ליה", "לא", "מדבריות", "נינהו"]

def words : List String := paragraph3 ++ paragraph4
abbrev domestic (leaveAtPassover returnAtRains : Bool) : Bool := !(leaveAtPassover && returnAtRains)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 1 = ["דר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 8 = ["לדבריו", "דר\"ש", "קאמר", "ליה", "וליה", "לא", "סבירא", "ליה"]) ∧
    (domestic false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 40).take 6 = ["ורבנן", "אמרו", "ליה", "לא", "מדבריות", "נינהו"]) ∧
    (domestic true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DomesticOrWildByPassoverPasture
