import VerifiedTalmud.Catalog
/-! 18b:16–18. The first flag marks a plant from the ground, the second one whose stalks grow singly. Bad is what grows from the ground stalk by stalk. He is taken to be the catalog’s Rabbi Yose bar Ḥanina, whose aliases include this spelling. The first flag marks wool, the second a diseased plant. Wool fibres split by nature; flax splits only when diseased. Ravina derives linen from “linen turbans” instead. -/
namespace Talmud.BadIsLinenFromTheGround
open Catalog

def paragraph16 : List String := ["ממאי", "דהאי", "בד", "כתנא", "הוא", "אמר", "רבי", "יוסף", "ברבי", "חנינא", "דבר", "העולה", "מן", "הקרקע", "בד", "בבד"]
def paragraph17 : List String := ["אימא", "עמרא", "עמרא", "מיפצל", "כיתנא", "נמי", "מיפצל", "על", "ידי", "לקותא", "מיפציל"]
def paragraph18 : List String := ["רבינא", "אמר", "מהכא", "(יחזקאל", "מד,", "יח)", "פארי", "פשתים", "יהיו", "על", "ראשם", "[ומכנסי", "פשתים", "יהיו", "על", "מתניהם", "לא", "יחגרו", "ביזע]"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev isBad (fromGround singleStalks : Bool) := fromGround && singleStalks
abbrev splits (isWool diseased : Bool) := isWool || diseased

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 5).take 5 = ["אמר", "רבי", "יוסף", "ברבי", "חנינא"]) else
  if p = «ravina-(i)» then decide ((words.drop 27).take 3 = ["רבינא", "אמר", "מהכא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 10).take 6 = ["דבר", "העולה", "מן", "הקרקע", "בד", "בבד"]) ∧
    (isBad true true = true ∧ isBad false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 20).take 7 = ["כיתנא", "נמי", "מיפצל", "על", "ידי", "לקותא", "מיפציל"]) ∧
    (splits true d = true ∧ splits false false = false ∧ splits false true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BadIsLinenFromTheGround
