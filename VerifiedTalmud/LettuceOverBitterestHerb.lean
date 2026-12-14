import VerifiedTalmud.Catalog
/-! 39a:9–10. Herb 1 is lettuce, herb 2 the bitterer merirata. The first flag applies Rabbi Oshaya’s rule; the second marks the search for the bitterest herb. Ravina, who rebukes him, is not linked because several bear the name. The flags mark a soft beginning and a hard end. The R. Yonatan quoted by Rabbi Shmuel bar Naḥmani is taken as Rabbi Yonatan ben Elazar, his usual teacher. -/
namespace Talmud.LettuceOverBitterestHerb
open Catalog

def paragraph9 : List String := ["רבינא", "אשכחיה", "לרב", "אחא", "בריה", "דרבא", "דהוה", "מהדר", "אמרירתא", "א\"ל", "מאי", "דעתיך", "דמרירין", "טפי", "והא", "חזרת", "תנן", "ותנא", "דבי", "שמואל", "חזרת", "וא\"ר", "אושעיא", "מצוה", "בחזרת", "ואמר", "רבא", "מאי", "חזרת", "חסא"]
def paragraph10 : List String := ["מאי", "חסא", "דחס", "רחמנא", "עילוון", "ואמר", "ר'", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "למה", "נמשלו", "מצריים", "כמרור", "לומר", "לך", "מה", "מרור", "זה", "שתחילתו", "רך", "וסופו", "קשה", "אף", "מצריים", "תחילתן", "רכה", "וסופן", "קשה", "א\"ל", "הדרי", "בי"]

def words : List String := paragraph9 ++ paragraph10
abbrev preferredHerb (oshayaRule seekBitterest : Bool) : Nat := if oshayaRule then 1 else if seekBitterest then 2 else 1
abbrev likeEgypt (softStart hardEnd : Bool) : Bool := softStart && hardEnd

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 3).take 3 = ["אחא", "בריה", "דרבא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 22).take 1 = ["אושעיא"]) else
  if p = «rava» then decide ((words.drop 26).take 1 = ["רבא"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 37).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan-b-elazar» then decide ((words.drop 41).take 1 = ["יונתן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     (words.drop 23).take 7 = ["מצוה", "בחזרת", "ואמר", "רבא", "מאי", "חזרת", "חסא"]) ∧
    (preferredHerb true b = 1 ∧ preferredHerb false true = 2) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     (words.drop 51).take 4 = ["שתחילתו", "רך", "וסופו", "קשה"] ∧
     (words.drop 57).take 4 = ["תחילתן", "רכה", "וסופן", "קשה"]) ∧
    (likeEgypt true h = h ∧ likeEgypt false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LettuceOverBitterestHerb
