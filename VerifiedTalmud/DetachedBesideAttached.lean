import VerifiedTalmud.Catalog
/-! 7:1:5. Beit Shammai hold that property declared ownerless for the poor alone is ownerless. The first flag marks Beit Shammai, the second a declaration for the poor alone. Rebbi Yose: there the case is something detached beside something attached, here attached beside attached, so the rule holds for all. Rebbi Yose is identified with Rabbi Yose bar Zevida by the project’s convention for the Jerusalem Talmud’s Amora (an assumption). The flag marks the detached-beside-attached case. -/
namespace Talmud.DetachedBesideAttached
open Catalog

def words : List String := ["בִּמְקוֹמוֹ", "שֶׁהוּא", "עוֹמֵד", "בְּצַד", "הַגַּת", "אוֹ", "בְצַד", "הַפִּרְצָה.", "מַתְנִיתָא", "דְּבֵית", "שַׁמַּאי", "דְּבֵית", "שַׁמַּאי", "אוֹמְרִין", "הֶבְקֵר", "עֲנִיִים", "הֶבְקֵר.", "אָמַר", "רִבִּי", "יוֹסֵי", "דִּבְרֵי", "הַכֹּל", "הִיא", "תַּמָּן", "דָּבָר", "תָּלוּשׁ", "בְּצַד", "דָּבָר", "מְחוּבָּר.", "בְּרַם", "הָכָא", "דָּבָר", "מְחוּבָּר", "בְּצַד", "דָּבָר", "מְחוּבָּר."]

abbrev ownerless (shammai forPoorOnly : Bool) : Bool := shammai || !forPoorOnly
abbrev allAgree (p : Person) (detachedBesideAttached : Bool) : Bool := decide (p = «rabbi-yose-b-zevida») && detachedBesideAttached

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 18).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 11).take 6 = ["דְּבֵית", "שַׁמַּאי", "אוֹמְרִין", "הֶבְקֵר", "עֲנִיִים", "הֶבְקֵר."]) ∧
    (ownerless true p = true ∧ ownerless false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 31).take 5 = ["דָּבָר", "מְחוּבָּר", "בְּצַד", "דָּבָר", "מְחוּבָּר."]) ∧
    (allAgree «rabbi-yose-b-zevida» d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DetachedBesideAttached
