import VerifiedTalmud.Catalog
/-! 5:3:2. The result is 0 for the owner’s boundary, 1 for the shepherd’s, 2 for the cow hand’s. The first flag marks that it was handed over on the eve of the holiday, the second that there is a single shepherd. The Mishnah, which gives the owner’s boundary, speaks of handing it over on the holiday itself. Then it is like the shepherd’s feet if there is a single shepherd, and like the cow hand’s if there is not; a baraita says the same. -/
namespace Talmud.FeetOfTheShepherd
open Catalog

def words : List String := ["הלכה:", "מַתְנִיתָה", "בְּשֶׁמְּסָרָהּ", "לוֹ", "בְיוֹם", "טוֹב.", "אֲבָל", "אִם", "מְסָרָהּ", "לוֹ", "מֵעֶרֶב", "יוֹם", "טוֹב.", "כְּרַגְלֵי", "הָרוֹעֶה.", "בְּשֶׁיֵּשׁ", "שָׁם", "רוֹעֶה", "אֶחָד.", "אֲבָל", "אִם", "אֵין", "שָׁם", "רוֹעֶה", "אֶחָד.", "כְּרַגְלֵי", "הַבַּקָּר.", "וְתַנֵּי", "כֵן.", "הַמּוֹסֵר", "בְּהֶמְתּוֹ", "לַבַּקָּר", "אַף", "עַל", "פִּי", "שֵׁלֹּא", "הוֹדִיעַ", "לַבַּקָּר", "הֲרֵי", "זוֹ", "כְרַגְלֵי", "הַבַּקָּר."]

abbrev boundaryOf (handedOnEve oneShepherd : Bool) : Nat := if !handedOnEve then 0 else if oneShepherd then 1 else 2

theorem textualCase (s : Bool) :
    ((words.drop 1).take 5 = ["מַתְנִיתָה", "בְּשֶׁמְּסָרָהּ", "לוֹ", "בְיוֹם", "טוֹב."]) ∧
    (boundaryOf false s = 0) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 15).take 4 = ["בְּשֶׁיֵּשׁ", "שָׁם", "רוֹעֶה", "אֶחָד."]) ∧
    (boundaryOf true true = 1 ∧ boundaryOf true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FeetOfTheShepherd
