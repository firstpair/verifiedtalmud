import VerifiedTalmud.Catalog
/-! 9:8:2–3. The first flag marks text carried over to the second column, the second that the witnesses sign below it. The remainder meant is the closing formula, “true, valid and clear”, and the bill stays valid when the witnesses sign below. The Hebrew gives the explanation in the name of רבי יוסי בר ביבון; the catalog has no entry for that spelling, so he is not named. The first flag marks a signature position invalid for a simple bill, the second that it is on the back. For a knotted bill it is valid, but only on the back. -/
namespace Talmud.TrueValidAndClear
open Catalog

def paragraph2 : List String := ["הלכה:", "שִׁיֵיר", "מִקְצָת", "הַגֵּט", "כול׳.", "מָהוּ", "שִׁיֵיר.", "אָמַר", "רִבִּי", "יוֹסֵי", "בַּר", "בַּיבוֹן.", "כְּגוֹן", "קַיָים", "שָׁרִיר", "וּבָרוּר."]
def paragraph3 : List String := ["וְגֵט", "פָּסוּל", "פָּשׁוּט", "בִּמְקוּשָּׁר", "כָּשֵׁר", "וּבִלְבַד", "מֵאַחֲרָיו."]

def words : List String := paragraph2 ++ paragraph3
abbrev valid (textCarriedOver witnessesBelow : Bool) : Bool := !textCarriedOver || witnessesBelow
abbrev knottedValid (invalidIfSimple onBack : Bool) : Bool := !invalidIfSimple || onBack

theorem textualCase (w : Bool) :
    ((words.drop 13).take 3 = ["קַיָים", "שָׁרִיר", "וּבָרוּר."]) ∧
    (valid true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b : Bool) :
    ((words.drop 20).take 3 = ["כָּשֵׁר", "וּבִלְבַד", "מֵאַחֲרָיו."]) ∧
    (knottedValid true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TrueValidAndClear
