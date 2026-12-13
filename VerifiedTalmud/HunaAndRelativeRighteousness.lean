import VerifiedTalmud.Catalog
/-! 71a:7. Read the relative comparison and the absolute exception on an illustrative discrete scale. A person strictly above the first comparator but below the maximum needs a gap of at least two. On this illustrative scale, exactly one level satisfies both comparisons precisely when the endpoints differ by two. -/
namespace Talmud.HunaAndRelativeRighteousness
open Catalog

def words : List String := ["(חבקוק", "א,", "יג)", "למה", "תביט", "בוגדים", "תחריש", "כבלע", "רשע", "צדיק", "ממנו", "אמר", "רב", "הונא", "צדיק", "ממנו", "בולע", "צדיק", "גמור", "אינו", "בולע"]

abbrev intermediate (lower person ceiling : Nat) := lower < person ∧ person < ceiling

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 12).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 14).take 3 = ["צדיק", "ממנו", "בולע"] ∧
     (words.drop 17).take 4 = ["צדיק", "גמור", "אינו", "בולע"]) ∧
    (intermediate a b c → a+2 ≤ c) := by
  refine ⟨by decide, ?_⟩
  unfold intermediate
  omega

theorem consequence (a c : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 7).take 4 = ["כבלע", "רשע", "צדיק", "ממנו"] ∧
     (words.drop 17).take 4 = ["צדיק", "גמור", "אינו", "בולע"]) ∧
    ((∃ b, intermediate a b c ∧ ∀ d, intermediate a d c → d = b) ↔ c = a+2) := by
  refine ⟨by decide, ?_⟩
  unfold intermediate; constructor
  · rintro ⟨b,h,u⟩; have e := u (a+1) (by omega); have f := u (c-1) (by omega); omega
  · intro h; exact ⟨a+1, by omega, fun d hd => by omega⟩

end Talmud.HunaAndRelativeRighteousness
