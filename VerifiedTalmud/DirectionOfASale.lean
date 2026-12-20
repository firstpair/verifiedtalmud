import VerifiedTalmud.Catalog
import VerifiedTalmud.PartialSale
/-! 5:3:1. Use whole parts. Head and windpipe of a small animal include the respective companion, which never in turn includes another part. Large-animal sales have no such inclusions. Compare the four possible starting parts and hold the sale of an entire part fixed. Use Rabbi Yitzḥak’s half-sale question and the earlier model in half shares. Both extensions agree at no sale and a whole head. The text about the whole cannot choose the intermediate value. -/
namespace Talmud.DirectionOfASale
open Catalog

def words : List String := ["משנה:", "הַמּוֹכֵר", "אֶת", "הָרֹאשׁ", "בִּבְהֵמָה", "גַסָּה", "לֹא", "מָכַר", "אֶת", "הָרַגְלַיִם", "מָכַר", "אֶת", "הָרַגְלַיִם", "לֹא", "מָכַר", "אֶת", "הָרֹאשׁ.", "מָכַר", "אֶת", "הַקָּנֶה", "לֹא", "מָכַר", "אֶת", "הַכָּבֵד", "מָכַר", "אֶת", "הַכָּבֵד", "לֹא", "מָכַר", "אֶת", "הַקָּנֶה.", "אֲבָל", "בְּדַקָּה", "מָכַר", "אֶת", "הָרֹאשׁ", "מָכַר", "אֶת", "הָרַגְלַיִם", "מָכַר", "אֶת", "הָרַגְלַיִם", "לֹא", "מָכַר", "אֶת", "הָרֹאשׁ.", "מָכַר", "אֶת", "הַקָּנֶה", "מָכַר", "אֶת", "הַכָּבֵד", "מָכַר", "אֶת", "הַכָּבֵד", "לֹא", "מָכַר", "אֶת", "הַקָּנֶה."]
def context5s3p2 : List String := ["הלכה:", "הַמּוֹכֵר", "אֶת", "הָרֹאשׁ", "בִּבְהֵמָה", "גַסָּה", "כול׳.", "רִבִּי", "יִצְחָק", "שָׁאַל.", "מָכַר", "חֲצִי", "הָרֹאשׁ", "מָכַר", "חֲצִי", "הָרַגְלַיִם.", "מָכַר", "חֲצִי", "קָנֶה", "מָכַר", "חֲצִי", "כָבֵד.", "[מָכַר", "חֲצִי", "הַכָּבֵד]", "מָכַר", "חֲצִי", "קָנֶה.", "נִישְׁמְעִינָהּ", "מֵהָדָא.", "מָכַר", "לוֹ", "יָד", "כְּמוֹת", "שֶׁהִיא", "רֹאשׁ", "כְּמוֹת", "שֶׁהוּא", "בְּנֵי", "מֵעַיִים", "כְּמוֹת", "שֶׁהֶן.", "נוֹתְנָן", "לַכֹּהֵן", "וְאֵינוֹ", "מְנַכֶּה", "לוֹ", "מִן", "הַדָּמִים.", "לְקָחָן", "בַּמִּשְׁקָל", "נוֹתְנָן", "לַכֹּהֵן", "וּמְנַכֶּה", "לוֹ", "מִן", "הַדָּמִים."]


inductive Part where
  | head | feet | windpipe | liver
  deriving DecidableEq
open Part
def companion (small : Bool) (sold : Part) : Option Part :=
  if small then
    match sold with
    | .head => some .feet
    | .windpipe => some .liver
    | _ => none
  else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((context5s3p2.drop 7).take 3 = ["רִבִּי", "יִצְחָק", "שָׁאַל."]) else
  false

theorem oneDirectionOnly (x : Part) :
    ((words.drop 10).take 7 = ["מָכַר", "אֶת", "הָרַגְלַיִם", "לֹא", "מָכַר", "אֶת", "הָרֹאשׁ."] ∧
     (words.drop 17).take 7 = ["מָכַר", "אֶת", "הַקָּנֶה", "לֹא", "מָכַר", "אֶת", "הַכָּבֵד"] ∧
     (words.drop 31).take 8 = ["אֲבָל", "בְּדַקָּה", "מָכַר", "אֶת", "הָרֹאשׁ", "מָכַר", "אֶת", "הָרַגְלַיִם"] ∧
     (words.drop 46).take 6 = ["מָכַר", "אֶת", "הַקָּנֶה", "מָכַר", "אֶת", "הַכָּבֵד"]) ∧
    (companion false x = none ∧ (companion true x).bind (companion true) = none) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem sizeMatters (x : Part) :
    ((words.drop 1).take 9 = ["הַמּוֹכֵר", "אֶת", "הָרֹאשׁ", "בִּבְהֵמָה", "גַסָּה", "לֹא", "מָכַר", "אֶת", "הָרַגְלַיִם"] ∧
     (words.drop 31).take 8 = ["אֲבָל", "בְּדַקָּה", "מָכַר", "אֶת", "הָרֹאשׁ", "מָכַר", "אֶת", "הָרַגְלַיִם"] ∧
     (words.drop 52).take 7 = ["מָכַר", "אֶת", "הַכָּבֵד", "לֹא", "מָכַר", "אֶת", "הַקָּנֶה."]) ∧
    (companion true x ≠ companion false x ↔ x = head ∨ x = windpipe) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem halfAHead (n : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (context5s3p2.drop 10).take 6 = ["מָכַר", "חֲצִי", "הָרֹאשׁ", "מָכַר", "חֲצִי", "הָרַגְלַיִם."] ∧
     (words.drop 31).take 8 = ["אֲבָל", "בְּדַקָּה", "מָכַר", "אֶת", "הָרֹאשׁ", "מָכַר", "אֶת", "הָרַגְלַיִם"]) ∧
    (n ≤ 2 → (PartialSale.includes «rabbi-yitzhak» true n = PartialSale.includes «rabbi-yitzhak» false n ↔ n = 0 ∨ n = 2)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have test := PartialSale.diagnostic n h
  omega

end Talmud.DirectionOfASale
