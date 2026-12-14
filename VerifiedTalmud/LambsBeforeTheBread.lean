import VerifiedTalmud.Catalog
/-! 45b:8–9. The second flag says bread is available. The baraita makes the lambs an obligation even without it. The first flag says the obligation of the bread has begun, which happened on entering the land. -/
namespace Talmud.LambsBeforeTheBread
open Catalog

def paragraph8 : List String := ["גמ׳", "תנו", "רבנן", "(ויקרא", "כג,", "יח)", "והקרבתם", "על", "הלחם", "חובה", "על", "הלחם", "שבעת", "כבשים", "תמימים", "אע\"פ", "שאין", "לחם"]
def paragraph9 : List String := ["א\"כ", "מה", "ת\"ל", "על", "הלחם", "מלמד", "שלא", "נתחייבו", "בכבשים", "קודם", "שנתחייבו", "בלחם", "דברי", "ר'", "טרפון"]

def words : List String := paragraph8 ++ paragraph9
abbrev lambsOffered (obligationBegan _breadAvailable : Bool) := obligationBegan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 32).take 1 = ["טרפון"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 12).take 3 = ["שבעת", "כבשים", "תמימים"]) ∧
    (lambsOffered true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (o b : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 24).take 6 = ["שלא", "נתחייבו", "בכבשים", "קודם", "שנתחייבו", "בלחם"]) ∧
    (lambsOffered o b = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases b <;> decide

end Talmud.LambsBeforeTheBread
