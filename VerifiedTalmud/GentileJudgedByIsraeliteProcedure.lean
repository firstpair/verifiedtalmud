import VerifiedTalmud.Catalog
/-! 57b:14–16. A court of twenty-three, two witnesses and a forewarning: one requirement each, three in all. Plain Rav Naḥman is taken to be Rav Naḥman bar Ya’akov. The flags mark that the woman is a betrothed young woman and that gentile law has no such category. With both, the gentile is judged by our law. -/
namespace Talmud.GentileJudgedByIsraeliteProcedure
open Catalog

def paragraph14 : List String := ["למאי", "הלכתא", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "לא", "נצרכה", "אלא", "לעדה", "ועדים", "והתראה"]
def paragraph15 : List String := ["מגרע", "גרע"]
def paragraph16 : List String := ["אלא", "א\"ר", "יוחנן", "לא", "נצרכה", "אלא", "לנערה", "המאורסה", "דלדידהו", "לית", "להו", "דדיינינן", "להו", "בדינא", "דידן"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev israeliteProcedure (court witnesses warning : Nat) : Nat := court + witnesses + warning
abbrev judgedByOurLaw (betrothedNaarah gentilesLackCategory : Bool) : Bool := betrothedNaarah && gentilesLackCategory

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 6).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c w f : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 6 = ["לא", "נצרכה", "אלא", "לעדה", "ועדים", "והתראה"]) ∧
    (c = 1 → w = 1 → f = 1 → israeliteProcedure c w f = 3) := by
  refine ⟨by decide, ?_⟩
  unfold israeliteProcedure
  omega

theorem consequence (b l : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 5 = ["לנערה", "המאורסה", "דלדידהו", "לית", "להו"]) ∧
    (judgedByOurLaw b l = true ↔ b = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> decide

end Talmud.GentileJudgedByIsraeliteProcedure
