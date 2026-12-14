import VerifiedTalmud.Catalog
/-! 23a:7. First flag: he would not have vowed had he known she would defy him; second: he came before a Sage. Rabbi Yose (the Tanna, rabbi-yose-b-chalafta, in a baraita) asked whether he would have vowed knowing she would go up; he said no. Rabbi Yose dissolved the vow on that opening. -/
namespace Talmud.VowAgainstThePilgrimageDissolved
open Catalog

def words : List String := ["ומי", "שרי", "כי", "האי", "גוונא", "אין", "והתניא", "מעשה", "באדם", "אחד", "שהדיר", "את", "אשתו", "מלעלות", "לרגל", "ועברה", "על", "דעתו", "ועלתה", "לרגל", "ובא", "לפני", "רבי", "יוסי", "אמר", "לו", "ואילו", "היית", "יודע", "שעוברת", "על", "דעתך", "ועולה", "לרגל", "כלום", "הידרתה", "אמר", "לו", "לא", "והתירו", "רבי", "יוסי"]

abbrev dissolved (wouldNotHaveVowed sageAsked : Bool) : Bool := wouldNotHaveVowed && sageAsked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 22).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 34).take 5 = ["כלום", "הידרתה", "אמר", "לו", "לא"]) ∧
    (dissolved true true = true ∧ dissolved false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 39).take 3 = ["והתירו", "רבי", "יוסי"]) ∧
    (dissolved true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VowAgainstThePilgrimageDissolved
