import VerifiedTalmud.Catalog
/-! 1:6:4. In the comparison with Rabbi Shimon, the appearance test reported in Rabbi Eliezer ben Yaakov’s name differs from the Sages’ test exactly at positive heights below a handbreadth. If height is measured in whole subdivisions, a witness to the difference exists precisely when a handbreadth has at least two subdivisions. -/
namespace Talmud.VineyardResidualHeight
open Catalog

def words : List String := ["רִבִּי", "שִׁמְעוֹן", "וְרִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב", "שְׁנֵיהֶן", "אָמְרוּ", "דָּבָר", "אֶחָד", "דְּאָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "רִבִּי", "יוֹנָתָן", "בְּשֵׁם", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב", "הַגּוֹמֵם", "אֶת", "כַּרְמוֹ", "פָּחוֹת", "מִטֶּפַח", "חַיָיב", "בְּעָרְלָה", "מִפְּנֵי", "מַרְאִית", "הָעַיִן", "דִּבְרֵי", "חֲכָמִים", "עַד", "שֶׁיִּגּוֹם", "מֵעִם", "הָאָרֶץ."]

def visibleRule (height hand : Nat) := height < hand
def groundRule (height : Nat) := height = 0

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 11).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 15).take 2 = ["רִבִּי", "יוֹנָתָן"]) else
  false

theorem textualCase (h u : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 22).take 10 = ["הַגּוֹמֵם", "אֶת", "כַּרְמוֹ", "פָּחוֹת", "מִטֶּפַח", "חַיָיב", "בְּעָרְלָה", "מִפְּנֵי", "מַרְאִית", "הָעַיִן"] ∧
     (words.drop 32).take 6 = ["דִּבְרֵי", "חֲכָמִים", "עַד", "שֶׁיִּגּוֹם", "מֵעִם", "הָאָרֶץ."]) ∧
    (0 < u → (¬ (visibleRule h u ↔ groundRule h) ↔ 0 < h ∧ h < u)) := by
  refine ⟨by decide, ?_⟩
  unfold visibleRule groundRule
  omega

theorem consequence (u : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 25).take 2 = ["פָּחוֹת", "מִטֶּפַח"] ∧
     (words.drop 36).take 2 = ["מֵעִם", "הָאָרֶץ."]) ∧
    (0 < u → ((∃ h, visibleRule h u ∧ ¬groundRule h) ↔ 2 ≤ u)) := by
  refine ⟨by decide, ?_⟩
  unfold visibleRule groundRule
  intro h
  constructor
  · rintro ⟨n,hn⟩
    omega
  · intro hu
    exact ⟨1,by omega⟩

end Talmud.VineyardResidualHeight
