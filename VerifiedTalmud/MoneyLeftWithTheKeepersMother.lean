import VerifiedTalmud.Catalog
/-! 42b:1, 42b:2, 42b:3. In Rava’s case the ordinary expectation of entrusting to household members covers the mother. Check what that presumption contributes when delivery is independently established. She says she had no notice that the money belonged to someone else. In this model the son’s silence matters only when no other notice supplied that knowledge. Her later oath addresses storage and theft. The son expects his mother to guard what she thinks is his with greater care. Rava nevertheless requires distinct sworn accounts for delivery and subsequent loss, one from each participant. -/
namespace Talmud.MoneyLeftWithTheKeepersMother
open Catalog

def paragraph1 : List String := ["כל", "המפקיד", "על", "דעת", "אשתו", "ובניו", "הוא", "מפקיד"]
def paragraph2 : List String := ["נימא", "לה", "לאימיה", "זילי", "שלימי", "אמרה", "לא", "אמר", "לי", "דלאו", "דידיה", "נינהו", "דאקברינהו"]
def paragraph3 : List String := ["נימא", "ליה", "אמאי", "לא", "אמרת", "לה", "אמר", "כ\"ש", "דכי", "אמינא", "לה", "דדידי", "נינהו", "טפי", "מזדהרא", "בהו"]
def context42ap12 : List String := ["ההוא", "גברא", "דאפקיד", "זוזי", "גבי", "חבריה", "אשלמינהו", "לאימיה", "ואותבינהו", "בקרטליתא", "ואיגנוב", "אמר", "רבא", "היכי", "נדיינו", "דייני", "להאי", "דינא"]
def context42ap13 : List String := ["נימא", "ליה", "לדידיה", "זיל", "שלים", "אמר"]
def context42bp4 : List String := ["אלא", "אמר", "רבא", "משתבע", "איהו", "דהנהו", "זוזי", "אשלמינהו", "לאימיה", "ומשתבעא", "אימיה", "דהנהו", "זוזי", "אותבינהו", "בקרטליתא", "ואיגנוב", "ופטור"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3

def handoff (household delivered : Bool) := household && delivered
def knowsDeposit (informed otherNotice : Bool) := informed || otherNotice
def combinedProof (sworeHandoff sworeLoss : Bool) := sworeHandoff && sworeLoss

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context42ap12.drop 11).take 2 = ["אמר", "רבא"]) else
  false

theorem household (delivered : Bool) :
    (inPassage «rava» = true ∧
     (context42ap13.drop 0).take 5 = ["נימא", "ליה", "לדידיה", "זיל", "שלים"] ∧
     (words.drop 0).take 8 = ["כל", "המפקיד", "על", "דעת", "אשתו", "ובניו", "הוא", "מפקיד"]) ∧
    (handoff true delivered ≠ handoff false delivered ↔ delivered = true) := by
  refine ⟨by decide, ?_⟩
  cases delivered <;> decide

theorem notice (notice : Bool) :
    ((context42bp4.drop 9).take 8 = ["ומשתבעא", "אימיה", "דהנהו", "זוזי", "אותבינהו", "בקרטליתא", "ואיגנוב", "ופטור"] ∧
     (words.drop 14).take 7 = ["לא", "אמר", "לי", "דלאו", "דידיה", "נינהו", "דאקברינהו"]) ∧
    (knowsDeposit true notice ≠ knowsDeposit false notice ↔ notice = false) := by
  refine ⟨by decide, ?_⟩
  cases notice <;> decide

theorem accounts (delivery loss : Bool) :
    (inPassage «rava» = true ∧
     (context42bp4.drop 3).take 6 = ["משתבע", "איהו", "דהנהו", "זוזי", "אשלמינהו", "לאימיה"] ∧
     (context42bp4.drop 9).take 8 = ["ומשתבעא", "אימיה", "דהנהו", "זוזי", "אותבינהו", "בקרטליתא", "ואיגנוב", "ופטור"] ∧
     (words.drop 32).take 5 = ["דדידי", "נינהו", "טפי", "מזדהרא", "בהו"]) ∧
    ((combinedProof delivery loss = true ↔ delivery = true ∧ loss = true) ∧ combinedProof false loss = combinedProof delivery false) := by
  refine ⟨by decide, ?_⟩
  cases delivery <;> cases loss <;> decide

end Talmud.MoneyLeftWithTheKeepersMother
