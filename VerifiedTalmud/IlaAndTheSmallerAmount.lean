import VerifiedTalmud.Catalog
/-! 8:1:2. Model Rabbi Hila’s distinction with a positive amount below the penalty threshold. Raising the threshold by one adds exactly the old positive boundary. In discrete units there is a positive subthreshold case precisely when the full measure exceeds one unit. -/
namespace Talmud.IlaAndTheSmallerAmount
open Catalog

def words : List String := ["הלכה:", "יוֹם", "הַכִּיפּוּרִים", "אָסוּר", "בַּאֲכִילָה", "וּבִשְׁתִיָיה", "כול׳.", "עָנוּשׁ", "כָּרֵת.", "וְאַתְּ", "אָמַר", "הָכֵין.", "אָמַר", "רִבִּי", "הִילָא.", "לְפָחוּת", "מִכְּשִׂיעוּרִין", "נִצְרָכָה."]

def gap (amount limit : Nat) := 0 < amount ∧ amount < limit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 13).take 2 = ["רִבִּי", "הִילָא."]) else
  false

theorem textualCase (a k : Nat) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 7).take 2 = ["עָנוּשׁ", "כָּרֵת."] ∧
     (words.drop 15).take 3 = ["לְפָחוּת", "מִכְּשִׂיעוּרִין", "נִצְרָכָה."]) ∧
    ((gap a (k+1) ∧ ¬ gap a k) ↔ 0 < a ∧ a = k) := by
  refine ⟨by decide, ?_⟩
  unfold gap
  omega

theorem consequence (k : Nat) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 1).take 6 = ["יוֹם", "הַכִּיפּוּרִים", "אָסוּר", "בַּאֲכִילָה", "וּבִשְׁתִיָיה", "כול׳."] ∧
     (words.drop 15).take 3 = ["לְפָחוּת", "מִכְּשִׂיעוּרִין", "נִצְרָכָה."]) ∧
    ((∃ a, gap a k) ↔ 1 < k) := by
  refine ⟨by decide, ?_⟩
  unfold gap
  constructor
  · rintro ⟨a,h,j⟩
    omega
  · intro h
    exact ⟨1,by decide,h⟩

end Talmud.IlaAndTheSmallerAmount
