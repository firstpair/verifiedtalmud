import VerifiedTalmud.Catalog
/-! 78b:1–2. The flags mark deviating from the terms and acting against the owner’s wishes; both together earn the name. The flags mark the dyer deviating and following Rabbi Meir. On his view the dyer pays the value of the wool. -/
namespace Talmud.DyedBlackInsteadOfRed
open Catalog

def paragraph1 : List String := ["נקרא", "גזלן"]
def paragraph2 : List String := ["הי", "רבי", "מאיר", "אילימא", "ר\"מ", "דצבע", "דתנן", "הנותן", "צמר", "לצבע", "לצבוע", "לו", "אדום", "וצבעו", "שחור", "שחור", "וצבעו", "אדום", "רבי", "מאיר", "אומר", "נותן", "לו", "דמי", "צמרו"]

def words : List String := paragraph1 ++ paragraph2
abbrev robber (deviated againstOwner : Bool) : Bool := deviated && againstOwner
abbrev paysWoolValue (deviated followsMeir : Bool) : Bool := deviated && followsMeir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 20).take 4 = ["רבי", "מאיר", "אומר", "נותן"]) else
  false

theorem textualCase (d o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 2 = ["נקרא", "גזלן"]) ∧
    (robber d o = true ↔ d = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> decide

theorem consequence (d m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 5 = ["לצבוע", "לו", "אדום", "וצבעו", "שחור"] ∧
     (words.drop 23).take 4 = ["נותן", "לו", "דמי", "צמרו"]) ∧
    (paysWoolValue d m = true ↔ d = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

end Talmud.DyedBlackInsteadOfRed
