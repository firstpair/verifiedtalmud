import VerifiedTalmud.Catalog
/-! 3:2:4. In response to Rabbi Berekhya’s objection, the square used for measurement is compatible with Rabban Shimon ben Gamliel’s denial of natural squareness exactly when someone supplies the square shape. When deliberate shaping is possible, a square result cannot by itself distinguish the natural shapes. The distinction becomes detectable precisely when no shaping is applied. -/
namespace Talmud.SquaresMadeAndFound
open Catalog

def words : List String := ["תַּנִּי.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "אֵין", "מְרוּבַּע", "מִשֵּׁשֶׁת", "יְמֵי", "בְּרֵאשִׁית.", "הָתִיב", "רִבִּי", "בְּרֶכְיָה.", "וְהָתַנִּינָן.", "גּוּפָהּ", "שֶׁלַּבַּהֶרֶת", "כִּגְרִיס", "הָאִיטַלְקִי", "מְרוּבַּע.", "אָמַר", "רִבִּי", "בִּיסְנָה.", "כָּל", "גַּרְמָא", "דָא", "דְלֵית", "הוּא", "מְרוּבַּע.", "וְלָמָּה", "תַנִּינָן", "מְרוּבַּע.", "יְרִבְעֶנָּה", "הוּא.", "וְהוּא", "כְנָעָה.", "מָלֵי", "קִיטְרִין.", "וְהָא", "אַרְכּוּבָה", "דַעֲיָלָא.", "עָגִיל", "הוּא", "מִלְּמַטָּה.", "אִית", "דְּבָעֵי", "מֵימַר.", "לֹא", "אָמַר", "רַבָּן", "גַּמְלִיאֵל", "אֶלָּא", "בַּבִּרְיוֹת.", "וְתַנִּי", "כֵן.", "מְרוּבַּע", "בְּאוֹכְלִין.", "אֵין", "מְרוּבַּע", "בַּבִּרְיוֹת."]

def measuredSquare (natural shaped : Bool) := natural || shaped

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  if p = «rabbi-berekhyah» then decide ((words.drop 12).take 2 = ["רִבִּי", "בְּרֶכְיָה."]) else
  if p = «rebbi-bisna» then decide ((words.drop 21).take 2 = ["רִבִּי", "בִּיסְנָה."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-berekhyah» = true ∧
     inPassage «rebbi-bisna» = true ∧
     (words.drop 6).take 5 = ["אֵין", "מְרוּבַּע", "מִשֵּׁשֶׁת", "יְמֵי", "בְּרֵאשִׁית."] ∧
     (words.drop 29).take 5 = ["וְלָמָּה", "תַנִּינָן", "מְרוּבַּע.", "יְרִבְעֶנָּה", "הוּא."]) ∧
    (measuredSquare false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-berekhyah» = true ∧
     inPassage «rebbi-bisna» = true ∧
     (words.drop 55).take 5 = ["מְרוּבַּע", "בְּאוֹכְלִין.", "אֵין", "מְרוּבַּע", "בַּבִּרְיוֹת."]) ∧
    (measuredSquare true s ≠ measuredSquare false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SquaresMadeAndFound
