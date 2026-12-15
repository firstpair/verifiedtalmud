import VerifiedTalmud.Catalog
/-! 3:3:1–2. The first flag marks dry food, the second heave (as opposed to sancta). The mishna allows eating dry food with impure hands with heave, but not with sancta. The first flag marks sancta, the second dry food. He asks whether there are dry foods with respect to sancta: for sancta nothing counts as dry. Rebbi Ḥananiah ben Antigonos (spelled חנניה here) is taken as rabbi-hanina-b-antigonos. -/
namespace Talmud.DryFoodsForSancta
open Catalog

def paragraph1 : List String := ["משנה:", "אוֹכְלִין", "אוֹכְלִים", "נְגוּבִים", "בְּיָדַיִם", "מְסוֹאָבוֹת", "בַּתְּרוּמָה", "אֲבָל", "לֹא", "בַּקּוֹדֶשׁ.", "הָאוֹנֵן", "וְהַמְּחוּסַּר", "כִּפּוּרִים", "צְרִיכִין", "טְבִילָה", "לַקּוֹדֶשׁ", "אֲבָל", "לֹא", "לַתְּרוּמָה:"]
def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "חֲנַנְיָה", "בֶּן", "אַנְטִיגֳנֹס.", "וְכִי", "יֵשׁ", "אוֹכְלִין", "נְגוּבִין", "אֶצֶל", "הַקּוֹדֶשׁ.", "תּוֹחֵף", "אֶת", "הַחֲרָרָה", "בְּשִׁפּוּד", "וְאוֹכֵל", "עִמָּהּ", "כְּזַיִת", "בָּשָׂר", "בִּתְרוּמָה", "אֲבָל", "לֹא", "בַקּוֹדֶשׁ."]

def words : List String := paragraph1 ++ paragraph2
abbrev mayEatUnwashed (dry heave : Bool) : Bool := dry && heave
abbrev dryCountsFor (sancta dry : Bool) : Bool := !sancta && dry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 21).take 4 = ["רִבִּי", "חֲנַנְיָה", "בֶּן", "אַנְטִיגֳנֹס."]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 1).take 9 = ["אוֹכְלִין", "אוֹכְלִים", "נְגוּבִים", "בְּיָדַיִם", "מְסוֹאָבוֹת", "בַּתְּרוּמָה", "אֲבָל", "לֹא", "בַּקּוֹדֶשׁ."]) ∧
    (mayEatUnwashed true h = h ∧ mayEatUnwashed false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 25).take 6 = ["וְכִי", "יֵשׁ", "אוֹכְלִין", "נְגוּבִין", "אֶצֶל", "הַקּוֹדֶשׁ."]) ∧
    (dryCountsFor true d = false ∧ dryCountsFor false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DryFoodsForSancta
