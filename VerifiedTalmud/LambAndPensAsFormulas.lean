import VerifiedTalmud.Catalog
/-! 13a:8. For both lamb and pens, use the baraita’s equivalence attributed to Rabbi Meir. Compare the three listed forms with the separate negative introduced in the resolution. Restrict the comparison to a negative continuation. Model Rabbi Abba’s explanation of the objection by supplying a commitment before the refusal for the attached prefix. The other parsing avoids that objection. -/
namespace Talmud.LambAndPensAsFormulas
open Catalog

def words : List String := ["כאימרא", "כדירים"]
def context13ap10 : List String := ["מאן", "שמעינן", "ליה", "דלא", "שני", "ליה", "אימרא", "לאימרא", "כאימרא", "רבי", "מאיר", "היא"]
def context13ap11 : List String := ["אימא", "סיפא", "וכולן", "לא", "אוכל", "לך", "מותר", "והתנן", "לקרבן", "לא", "אוכל", "לך", "רבי", "מאיר", "אוסר", "ואמר", "רבי", "אבא", "נעשה", "כאומר", "לקרבן", "יהא", "לפיכך", "לא", "אוכל", "לך"]
def context13ap9 : List String := ["תנא", "אימרא", "לאימרא", "כאימרא", "דירים", "לדירים", "כדירים", "עצים", "לעצים", "כעצים", "אישים", "לאישים", "כאישים", "מזבח", "למזבח", "כמזבח", "היכל", "להיכל", "כהיכל", "ירושלים", "לירושלים", "כירושלים", "כולן", "שאוכל", "לך", "אסור", "לא", "אוכל", "לך", "מותר"]
def context13ap12 : List String := ["לא", "קשיא", "הא", "דאמר", "לא", "אימרא", "הא", "דאמר", "לאימרא"]


inductive Wording where
  | bare | prefixed | likeIt | separatedNo
  deriving DecidableEq
def baraita (affirm : Bool) : Wording → Bool
  | .separatedNo => false
  | _ => affirm
def inferredCommitment (affirm : Bool) (w : Wording) := affirm || decide (w = .prefixed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context13ap10.drop 9).take 3 = ["רבי", "מאיר", "היא"]) else
  if p = «rabbi-abba» then decide ((context13ap11.drop 16).take 2 = ["רבי", "אבא"]) else
  false

theorem variants (w : Wording) (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (context13ap9.drop 1).take 6 = ["אימרא", "לאימרא", "כאימרא", "דירים", "לדירים", "כדירים"] ∧
     (words.drop 0).take 2 = ["כאימרא", "כדירים"]) ∧
    (w ≠ .separatedNo → baraita b w = baraita b .likeIt) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

theorem punctuation (w : Wording) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-abba» = true ∧
     (context13ap12.drop 2).take 7 = ["הא", "דאמר", "לא", "אימרא", "הא", "דאמר", "לאימרא"] ∧
     (words.drop 0).take 1 = ["כאימרא"]) ∧
    (inferredCommitment false w ≠ baraita false w ↔ w = .prefixed) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.LambAndPensAsFormulas
