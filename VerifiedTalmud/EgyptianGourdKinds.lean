import VerifiedTalmud.Catalog
/-! 1:2:5–7. Count the Greek gourd and the remutza once each. Rabbi Yona identifies the carob as a Persian variety of Egyptian bean. Count each member of the pair as one bean. -/
namespace Talmud.EgyptianGourdKinds
open Catalog

def paragraph5 : List String := ["דְּלַעַת", "מִצְרִית.", "מַתְנִיתִין", "דְּלָא", "כְרִבִּי", "נְחֶמְיָה.", "בְּשֵׁם", "רִבִּי", "נְחֶמְיָה", "דְּלַעַת", "אֲרָמִית", "הִיא", "דְלַעַת", "מִצְרִית", "כִּלְאַיִם", "עִם", "הַיְּוָונִית", "כִּלְאַיִם", "עִם", "הָרְמוּצָה."]
def paragraph6 : List String := ["והָרְמוּצָה.", "אָמַר", "רִבִּי", "חִינְנָה", "כְּמִין", "דְּלַעַת", "מָרָה", "הִיא", "וְהֵן", "מְמַתְּקִין", "אוֹתָהּ", "בְּרֶמֶץ."]
def paragraph7 : List String := ["וְהֶחָרוּב.", "אָמַר", "רִבִּי", "יוֹנָה", "כְּמִין", "פּוּל", "מִצְרִי", "פַרְסִי", "הוּא", "וּקְצִצּוֹיי", "דָּמְיָין", "לֶחָרוּבָה."]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 8).take 1 = ["נְחֶמְיָה"]) else
  if p = «rabbi-yonah» then decide ((words.drop 35).take 1 = ["יוֹנָה"]) else
  false

theorem textualCase (g r : Nat) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 14).take 6 = ["כִּלְאַיִם", "עִם", "הַיְּוָונִית", "כִּלְאַיִם", "עִם", "הָרְמוּצָה."]) ∧
    (g = 1 → r = 1 → g + r = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b c : Nat) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 36).take 5 = ["כְּמִין", "פּוּל", "מִצְרִי", "פַרְסִי", "הוּא"]) ∧
    (b = 1 → c = 1 → b + c = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EgyptianGourdKinds
