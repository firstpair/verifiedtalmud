import VerifiedTalmud.Catalog
/-! 3:4:3. The first flag marks the reading “slaughtered”, the second “torn out”. One Sage reads one, the other the other; the text does not say which. Two readings (1 slaughtered, 2 torn), one each by Rebbi Ḥanina and Rebbi Joshua ben Levi. Rebbi Ḥanina (spelled חנינה) is taken as rabbi-chanina-b-chama, Rebbi Joshua ben Levi’s colleague. -/
namespace Talmud.SlaughteredOrTornFromTheNorth
open Catalog

def words : List String := ["כָּתוּב", "קֶרֶץ", "מִצָּפֹון", "בָּא", "בָהּ.", "רִבִּי", "חֲנִינָה", "וְרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "חַד", "אָמַר", "נְכוֹסָה.", "וְחוֹרָנָה", "אָמַר.", "נְסוֹחָה.", "מָאן", "דְּאָמַר.", "נְכוֹסָא.", "מִן", "הָדָא.", "הֵבִיאוּ", "לֹו", "אֶת", "הַתָּמִיד.", "קְרָצוֹ.", "מָאן", "דְּאָמַר.", "נְסוֹחָה.", "מַגְלִיָינָא.", "מֵחוֹמֶר", "קוֹרַצְתִּי", "גַם", "אָנִי."]

abbrev attested (slaughtered torn : Bool) : Bool := slaughtered || torn
abbrev readings : List Nat := [1, 2]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 5).take 2 = ["רִבִּי", "חֲנִינָה"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 7).take 4 = ["וְרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 11).take 6 = ["חַד", "אָמַר", "נְכוֹסָה.", "וְחוֹרָנָה", "אָמַר.", "נְסוֹחָה."]) ∧
    (attested s t = true ↔ (s = true ∨ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 5 = ["כָּתוּב", "קֶרֶץ", "מִצָּפֹון", "בָּא", "בָהּ."]) ∧
    (readings.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughteredOrTornFromTheNorth
