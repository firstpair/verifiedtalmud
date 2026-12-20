import VerifiedTalmud.Catalog
/-! 129b:3, 129b:10. Rav Sheshet can construe the others as eligible heirs under Yoḥanan ben Beroka. For such an heir this case needs no help from the gift wording in another clause. In reconciling Rava’s report about Reish Lakish, assume the other recipient has a gift clause. Only a short enough interval carries its force across the two clauses. -/
namespace Talmud.InheritanceLanguageForTwoRecipients
open Catalog

def paragraph3 : List String := ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "בראוי", "ליורשו", "ור'", "יוחנן", "בן", "ברוקה", "היא"]
def paragraph10 : List String := ["לא", "קשיא", "כאן", "בתוך", "כדי", "דבור", "כאן", "לאחר", "כדי", "דבור"]
def context129bp9 : List String := ["לימא", "נמי", "תיהוי", "תיובתיה", "דריש", "לקיש", "ותסברא", "והא", "אמר", "רבא", "הלכתא", "כותיה", "דריש", "לקיש", "בהני", "תלת"]
def context129ap13 : List String := ["אמר", "רב", "ששת", "מנא", "אמינא", "לה", "דתניא", "האומר", "תנו", "שקל", "לבני", "בשבת", "וראוין", "ליתן", "סלע", "נותן", "להן", "סלע", "ואם", "אמר", "אל", "תתנו", "להן", "אלא", "שקל", "אין", "נותנין", "להן", "אלא", "שקל", "ואם", "אמר", "אם", "מתו"]
def context129bp1 : List String := ["יירשו", "אחרים", "תחתיהם", "בין", "שאמר", "תנו", "בין", "שאמר", "אל", "תתנו", "אין", "נותנין", "להן", "אלא", "שקל"]
def words : List String := paragraph3 ++ paragraph10

def effective (eligible expressGift nearbyGift : Bool) := eligible || expressGift || nearbyGift

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 9).take 3 = ["יוחנן", "בן", "ברוקה"]) else
  if p = «rava» then decide ((context129bp9.drop 8).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context129bp9.drop 4).take 2 = ["דריש", "לקיש"]) else
  false

theorem eligible (adjacent : Bool) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     (context129ap13.drop 0).take 3 = ["אמר", "רב", "ששת"] ∧
     (context129bp1.drop 0).take 3 = ["יירשו", "אחרים", "תחתיהם"] ∧
     (words.drop 0).take 8 = ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "בראוי", "ליורשו"]) ∧
    (effective true false adjacent = true ∧ effective false false adjacent = adjacent) := by
  refine ⟨by decide, ?_⟩
  cases adjacent <;> decide

theorem timing (heir own : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 8 = ["כאן", "בתוך", "כדי", "דבור", "כאן", "לאחר", "כדי", "דבור"]) ∧
    ((effective heir own true ≠ effective heir own false ↔ heir = false ∧ own = false)) := by
  refine ⟨by decide, ?_⟩
  cases heir <;> cases own <;> decide

end Talmud.InheritanceLanguageForTwoRecipients
