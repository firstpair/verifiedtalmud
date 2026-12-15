import VerifiedTalmud.Catalog
/-! 7:3:10. The court condition covers both disqualified and lost units. Count distinct affected units once each. Both kinds have the same supplier and are counted at the same rate. -/
namespace Talmud.TheNestSuppliersReplacementDuty
open Catalog

def words : List String := ["הָאִשָּׁה", "הַזֹּאת", "בַּמֶּה", "הִיא", "מִתְכַּפֶּרֶת.", "אָמַר", "רִבִּי", "יִצְחָק.", "תְּנַיי", "בֵית", "דִּין", "הוּא", "הַמְסַפֵּק", "אֶת", "הַקִּינִּים", "הוּא", "מְסַפֵּק", "אֶת", "הַפְּסוּלוֹת", "וְאֵת", "הָאוֹבְדוֹת."]

abbrev replacements (invalid lost : Nat) := invalid + lost

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 6).take 2 = ["רִבִּי", "יִצְחָק."]) else
  false

theorem textualCase (i l : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 8).take 4 = ["תְּנַיי", "בֵית", "דִּין", "הוּא"] ∧
     (words.drop 12).take 9 = ["הַמְסַפֵּק", "אֶת", "הַקִּינִּים", "הוּא", "מְסַפֵּק", "אֶת", "הַפְּסוּלוֹת", "וְאֵת", "הָאוֹבְדוֹת."]) ∧
    (replacements i l - i = l ∧ replacements i l - l = i) := by
  refine ⟨by decide, ?_⟩
  unfold replacements; omega

theorem consequence (i l : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 17).take 4 = ["אֶת", "הַפְּסוּלוֹת", "וְאֵת", "הָאוֹבְדוֹת."]) ∧
    (replacements (i+1) l = replacements i (l+1)) := by
  refine ⟨by decide, ?_⟩
  unfold replacements; omega

end Talmud.TheNestSuppliersReplacementDuty
