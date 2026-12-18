import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5:1:9. The objection contrasts a daytime sign with a nighttime act. If the sign is made earlier, it can remain relevant exactly when its duration reaches the interval between the two events. For any two distinct ordered times, both continued availability and loss of a sign are consistent with those times alone. The example challenges the inference from different times to irrelevance. -/
namespace Talmud.GamlielAndTheTimeOfMarking
open Catalog

def words : List String := ["חֲבֵרַיָיא", "אָמְרֵי", "יְאוּת", "אָמַר", "רַבַּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "וְקַשְׁיָא", "עַל", "דְּרַבָּנִין.", "לֹא", "בַיּוֹם", "הוּא", "מְצַיֵין.", "לֹא", "בַלַּיְלָה", "הוּא", "גוֹנֵב.", "אָמַר", "לוֹן", "רִבִּי", "מָנָא", "מִבְּיוֹם", "כַּיי", "דְּאָמַר", "רִבִּי", "חְנִינָה", "חָתַר", "בַּחוֹשֶׁךְ", "בָּתִּים", "יוֹמָם", "חִתְּמוּ", "לָמוֹ", "לֹא", "רָאוּ", "אוֹר.", "מִיּוֹמָם", "חִתְּמוּ", "לָמוֹ.", "כָּךְ", "הָיוּ", "אַנְשֵׁי", "דּוֹר", "הַמַּבּוּל", "עוֹשִׂין", "הָיוּ", "רוֹשְׁמִין", "בָּאֳפּוֹבַּלְסַמּוֹן", "וּבָאִין", "וְגוֹנְבִין", "בַּלַּיְלָה.", "כָּךְ", "דְּרָשָׁהּ", "רִבִּי", "חֲנִינָא", "בְצִיפּוֹרִין.", "אִיתְעֲבִוד", "תְּלַת", "מֵאָה", "חַתִּירָן", "בָּתִּים."]

def available (mark take lasts : Nat) := mark ≤ take ∧ take ≤ mark + lasts

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 4).take 4 = ["רַבַּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «mana-maaser-markers» then decide ((words.drop 21).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 26).take 2 = ["רִבִּי", "חְנִינָה"]) else
  if p = «book-of-job» then decide ((words.drop 28).take 3 = ["חָתַר", "בַּחוֹשֶׁךְ", "בָּתִּים"]) else
  false

theorem textualCase (m t d : Nat) :
    (participant «mana-maaser-markers» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «book-of-job» = true) ∧
    ((inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 11).take 4 = ["לֹא", "בַיּוֹם", "הוּא", "מְצַיֵין."] ∧
     (words.drop 15).take 4 = ["לֹא", "בַלַּיְלָה", "הוּא", "גוֹנֵב."] ∧
     (words.drop 37).take 3 = ["מִיּוֹמָם", "חִתְּמוּ", "לָמוֹ."]) ∧
    (m ≤ t → (available m t d ↔ t-m ≤ d))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold available
  omega

theorem consequence (m t : Nat) :
    (participant «mana-maaser-markers» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «book-of-job» = true) ∧
    ((inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 46).take 6 = ["הָיוּ", "רוֹשְׁמִין", "בָּאֳפּוֹבַּלְסַמּוֹן", "וּבָאִין", "וְגוֹנְבִין", "בַּלַּיְלָה."] ∧
     (words.drop 52).take 5 = ["כָּךְ", "דְּרָשָׁהּ", "רִבִּי", "חֲנִינָא", "בְצִיפּוֹרִין."]) ∧
    (m < t → available m t (t-m) ∧ ¬ available m t (t-m-1))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold available
  omega

end Talmud.GamlielAndTheTimeOfMarking
