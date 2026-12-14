import VerifiedTalmud.Catalog
/-! 4:4:3–4. Encode seed, greens and stalks as one, two and three in the stated dill schedule. The next paragraph discusses the scope of agreement. In the schedule under discussion, the seed-only purpose is the unique one that omits the greens. -/
namespace Talmud.DillSowingPurpose
open Catalog

def paragraph3 : List String := ["תַּנֵּי", "שֶׁבֶת", "שֶׁזְּרָעָהּ", "לְזֶרַע", "מִתְעַשֶּׂרֶת", "זֶרַע", "וְאֵינָהּ", "מִתְעַשֶּׂרֶת", "יָרָק.", "זָרַע", "לְיָרָק", "מִתְעַשֶּׂרֶת", "זֶרַע", "וְיָרָק", "וְאֵינָהּ", "מִתְעַשֶּׂרֶת", "זֵירִין.", "זְרָעָהּ", "לְזֵירִין", "מִתְעַשֶּׂרֶת", "זֶרַע", "וְיָרָק", "וְזֵירִין.", "וְתַנִּינָן", "אֵין", "לָךְ", "מִתְעַשֶּׂר", "זֶרַע", "וְיָרָק", "אֶלָּא", "שִׁחָלַיִים", "וְגַרְגִּר", "בַּלְבָד.", "כֵּינִי", "מַתְנִיתָא", "אֵין", "לָךְ", "דָּבָר", "שֶׁזְּרָעוֹ", "לְזֶרַע", "מִתְעַשֶּׂר", "זֶרַע", "וְיָרָק", "אֶלָּא", "שִׁיחָלַיִים", "וְגַרְגִּר", "בַּלְבָד."]
def paragraph4 : List String := ["מַה", "פְלִיגִין", "בְּשֶׁזְּרָעוֹ", "לְזֶרַע", "אֲבָל", "אִם", "זְרָעוֹ", "לְיָרָק", "אַף", "רַבָּנִין", "מוֹדֵיי.", "וְתַנֵּי", "כֵן", "נְהִגִין", "בְּבֵיתַנִּיָין", "בְּיַרְקוֹ", "בְּהֵיתֵר", "דִּבְרֵי", "רִבִּי", "לִיעֶזֶר.", "לֹא", "אָמַר", "אֶלָּא", "דִּבְרֵי", "רִבִּי", "לִיעֶזֶר", "הָא", "דִּבְרֵי", "הַכֹּל", "חַיָיב."]

def words : List String := paragraph3 ++ paragraph4
inductive Purpose where
 | seed | leaf | stalk
 deriving DecidableEq
def parts : Purpose → List Nat
 | .seed => [1]
 | .leaf => [1,2]
 | .stalk => [1,2,3]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 66).take 1 = ["לִיעֶזֶר."]) else
  false

theorem textualCase (p : Purpose) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 8 = ["זָרַע", "לְיָרָק", "מִתְעַשֶּׂרֶת", "זֶרַע", "וְיָרָק", "וְאֵינָהּ", "מִתְעַשֶּׂרֶת", "זֵירִין."] ∧
     (words.drop 17).take 6 = ["זְרָעָהּ", "לְזֵירִין", "מִתְעַשֶּׂרֶת", "זֶרַע", "וְיָרָק", "וְזֵירִין."]) ∧
    ((parts p).length = 3 ↔ p = .stalk) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Purpose) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 47).take 11 = ["מַה", "פְלִיגִין", "בְּשֶׁזְּרָעוֹ", "לְזֶרַע", "אֲבָל", "אִם", "זְרָעוֹ", "לְיָרָק", "אַף", "רַבָּנִין", "מוֹדֵיי."] ∧
     (words.drop 64).take 3 = ["דִּבְרֵי", "רִבִּי", "לִיעֶזֶר."]) ∧
    (2 ∉ parts p ↔ p = .seed) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DillSowingPurpose
