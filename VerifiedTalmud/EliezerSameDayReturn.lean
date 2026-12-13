import VerifiedTalmud.Catalog
/-! 3:5:1. For Rabbi Eliezer’s objection, thirty initial cemetery days add nothing to the count. The prior-day count still vanishes exactly on a same-day return, assuming chronological order. The elapsed calendar-day test survives shifting both dates together. It does not settle other requirements for the offering. -/
namespace Talmud.EliezerSameDayReturn
open Catalog

def words : List String := ["משנה:", "מִי", "שֶׁנָּזַר", "וְהוּא", "בְּבֵית", "הַקְּבָרוֹת", "אֲפִילוּ", "הָיָה", "שָׁם", "שְׁלֹשִׁים", "יוֹם", "אֵין", "עוֹלִין", "לוֹ", "מִן", "הַמִּנְיָין", "וְאֵינוֹ", "מֵבִיא", "קָרְבַּן", "טוּמְאָה.", "יָצָא", "וְנִכְנַס", "עוֹלִין", "לוֹ", "מִן", "הַמִּנְיָין", "וּמֵבִיא", "קָרְבַּן", "טוּמְאָה.", "רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "לֹא", "בוֹ", "בַיּוֹם", "שֶׁנֶּאֱמַר", "וְהַיָּמִים", "הָרִאשׁוֹנִים", "יִפְּלוּ", "עַד", "שֶׁיְּהוּ", "לוֹ", "יָמִים", "רִאשׁוֹנִים."]

def earlier (exitDay back : Nat) := back - exitDay
def initialCredit (_inside : Nat) := 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 29).take 2 = ["רִבִּי", "אֱלִיעֶזֶר"]) else
  false

theorem textualCase (d r : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 10 = ["אֲפִילוּ", "הָיָה", "שָׁם", "שְׁלֹשִׁים", "יוֹם", "אֵין", "עוֹלִין", "לוֹ", "מִן", "הַמִּנְיָין"] ∧
     (words.drop 32).take 12 = ["לֹא", "בוֹ", "בַיּוֹם", "שֶׁנֶּאֱמַר", "וְהַיָּמִים", "הָרִאשׁוֹנִים", "יִפְּלוּ", "עַד", "שֶׁיְּהוּ", "לוֹ", "יָמִים", "רִאשׁוֹנִים."]) ∧
    (d ≤ r → (initialCredit 30 + earlier d r = 0 ↔ d = r)) := by
  refine ⟨by decide, ?_⟩
  unfold initialCredit earlier
  omega

theorem consequence (d r k : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 9 = ["יָצָא", "וְנִכְנַס", "עוֹלִין", "לוֹ", "מִן", "הַמִּנְיָין", "וּמֵבִיא", "קָרְבַּן", "טוּמְאָה."] ∧
     (words.drop 29).take 6 = ["רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "לֹא", "בוֹ", "בַיּוֹם"]) ∧
    (earlier (d+k) (r+k) = earlier d r) := by
  refine ⟨by decide, ?_⟩
  unfold earlier
  omega

end Talmud.EliezerSameDayReturn
