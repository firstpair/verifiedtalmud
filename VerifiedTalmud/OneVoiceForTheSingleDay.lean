import VerifiedTalmud.Catalog
/-! 7b:8. Count days backwards and exclude the festival itself. This tests the reported proposal only. Count distinct catalog identities across the two reports after applying the answer. -/
namespace Talmud.OneVoiceForTheSingleDay
open Catalog

def words : List String := ["גופא", "נחום", "המדי", "אומר", "אינו", "אסור", "אלא", "יום", "אחד", "לפני", "אידיהן", "אמרו", "לו", "נשתקע", "הדבר", "ולא", "נאמר", "והאיכא", "רבנן", "בתראי", "דקיימי", "כוותיה", "מאן", "חכמים", "נחום", "המדי", "הוא"]

abbrev beforeFestival (days : Nat) := 0 < days ∧ days ≤ 1
abbrev voices (first second : Person) := if first = second then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «nahum-hamedi» then decide ((words.drop 1).take 2 = ["נחום", "המדי"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «nahum-hamedi» = true ∧
     (words.drop 4).take 7 = ["אינו", "אסור", "אלא", "יום", "אחד", "לפני", "אידיהן"]) ∧
    (beforeFestival d ↔ d = 1) := by
  refine ⟨by decide, ?_⟩
  unfold beforeFestival; omega

theorem consequence  :
    (inPassage «nahum-hamedi» = true ∧
     (words.drop 22).take 5 = ["מאן", "חכמים", "נחום", "המדי", "הוא"]) ∧
    (voices «nahum-hamedi» «nahum-hamedi» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneVoiceForTheSingleDay
