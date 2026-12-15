import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 41a:2–3. The first flag marks an animal counted as a firstborn, the second birth by caesarean section. Rav Huna son of Rav Natan reads the baraita as speaking of a firstborn born by caesarean section, which has no firstborn sanctity. The flags are as before. Firstborn status already depends on “opening the womb”, so the exclusion of a caesarean birth follows from that verse and needs no other source. -/
namespace Talmud.CaesareanFirstbornNotTheBaraitasCase
open Catalog

def paragraph2 : List String := ["קתני", "מיהת", "יוצא", "דופן", "דלא", "מאי", "לאו", "יוצא", "דופן", "דקדשים", "אמר", "רב", "הונא", "בריה", "דרב", "נתן", "לא", "יוצא", "דופן", "דבכור"]
def paragraph3 : List String := ["בכור", "מפטר", "רחם", "נפקא"]

def words : List String := paragraph2 ++ paragraph3
abbrev firstbornHoly (claimedFirstborn caesarean : Bool) : Bool := claimedFirstborn && !caesarean

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 11).take 5 = ["רב", "הונא", "בריה", "דרב", "נתן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     (words.drop 16).take 4 = ["לא", "יוצא", "דופן", "דבכור"]) ∧
    (firstbornHoly f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     (words.drop 20).take 4 = ["בכור", "מפטר", "רחם", "נפקא"]) ∧
    (firstbornHoly true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CaesareanFirstbornNotTheBaraitasCase
