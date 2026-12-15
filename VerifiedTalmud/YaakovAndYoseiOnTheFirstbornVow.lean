import VerifiedTalmud.Catalog
/-! 4b:6–7. First flag: the vow is “like a firstborn”; second: a vow must attach to something itself forbidden by a vow. Rabbi Yaakov, who does not require that, forbids; Rabbi Yosei (the Tanna rabbi-yose-b-chalafta), who does, permits. First flag: the view follows Rabbi Yosei; second: it follows Rabbi Yaakov. The Gemara suggests Rabbi Yehuda sides with Rabbi Yaakov (no vowable item needed) and Rabbi Shimon (taken as Rabbi Shimon bar Yoḥai) with Rabbi Yosei. -/
namespace Talmud.YaakovAndYoseiOnTheFirstbornVow
open Catalog

def paragraph6 : List String := ["לימא", "בפלוגתא", "דהני", "תנאי", "קמיפלגי", "דתנן", "הרי", "עלי", "כבכור", "רבי", "יעקב", "אוסר", "ור'", "יוסי", "מתיר"]
def paragraph7 : List String := ["מאי", "לאו", "ר'", "יהודה", "סבר", "לה", "כר'", "יעקב", "דאמר", "לא", "בעינן", "דבר", "הנידר", "ור'", "שמעון", "סבר", "לה", "כר'", "יוסי", "דאמר", "בעינן", "דבר", "הנידר"]

def words : List String := paragraph6 ++ paragraph7
abbrev forbidden (likeFirstborn needVowable : Bool) : Bool := likeFirstborn && !needVowable
abbrev requiresVowable (followsYosei followsYaakov : Bool) : Bool := followsYosei && !followsYaakov

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 13).take 1 = ["יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 1 = ["יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 29).take 1 = ["שמעון"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 3 = ["הרי", "עלי", "כבכור"]) ∧
    (forbidden true false = true ∧ forbidden true true = false ∧ forbidden false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 5 = ["דאמר", "לא", "בעינן", "דבר", "הנידר"]) ∧
    (requiresVowable true false = true ∧ requiresVowable f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.YaakovAndYoseiOnTheFirstbornVow
