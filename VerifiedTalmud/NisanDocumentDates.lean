import VerifiedTalmud.Catalog
/-! 1:8:3. Use the dates in Rav Hamnuna’s example. Count the payment date in both conventions and the writing date only in the inclusive count. Fix the payment date and recover the earlier date from the nine elapsed days. -/
namespace Talmud.NisanDocumentDates
open Catalog

def words : List String := ["רַב", "הַמְנוּנָא", "אָמַר.", "נִכְתְּבָה", "אוֹנוֹ", "בְּאֶחָד", "בְּנִיסָן", "נִיתַּן", "הַכֶּסֶף", "בָּעֲשָׂרָה", "בְנִיסָן", "צְרִיכִין", "לִכְתּוֹב.", "אַף", "עַל", "פִּי", "שֶׁכָּתַבְנוּ", "כְתָב", "בְּאֶחָד", "בְּנִיסָן", "כֵּן", "נִגְמַר", "שֶׁיִּתֵּן", "הַכֶּסֶף", "בָּעֲשָׂרָה", "בְנִיסָן."]

def elapsed (written paid : Nat) := paid - written

theorem textualCase (w p : Nat) :
    ((words.drop 3).take 4 = ["נִכְתְּבָה", "אוֹנוֹ", "בְּאֶחָד", "בְּנִיסָן"] ∧
     (words.drop 7).take 4 = ["נִיתַּן", "הַכֶּסֶף", "בָּעֲשָׂרָה", "בְנִיסָן"]) ∧
    (w = 1 → p = 10 → (elapsed w p = 9 ∧ elapsed w p + 1 = 10)) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed
  omega

theorem consequence (w : Nat) :
    ((words.drop 17).take 3 = ["כְתָב", "בְּאֶחָד", "בְּנִיסָן"] ∧
     (words.drop 22).take 4 = ["שֶׁיִּתֵּן", "הַכֶּסֶף", "בָּעֲשָׂרָה", "בְנִיסָן."]) ∧
    (elapsed w 10 = 9 ↔ w = 1) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed
  omega

end Talmud.NisanDocumentDates
