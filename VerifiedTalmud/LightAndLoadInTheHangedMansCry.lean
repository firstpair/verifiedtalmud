import VerifiedTalmud.Catalog
/-! 6:8:2–3. The Mishnah as “we” teach it reads קַלֵּינִי, an expression of lightness, and some Tannaim read קַל אָנִי, “I am a load”. One reading of each kind makes two. The flags mark that we follow Rebbi Meïr and that the person cursed the Name. For Rebbi Meïr the blasphemer then also violates a prohibition, a view the anonymous Mishnah does not share. -/
namespace Talmud.LightAndLoadInTheHangedMansCry
open Catalog

def paragraph2 : List String := ["הלכה:", "אָמַר", "רַבִּי", "מֵאִיר", "כול׳.", "אֲנָן", "תַּנִּינָן.", "קַלֵּינִי.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "קַל", "אָנִי.", "מָאן", "דָּמַר", "קַלֵּינִי.", "לֵית", "הוּא", "אֶלָּא", "קָלִיל.", "מַה", "דָמַר.", "קַל", "אָנִי.", "לֵית", "הוּא", "אֶלָּא", "נְטִיל."]
def paragraph3 : List String := ["מַתְנִיתָא", "דְלָא", "כְרִבִּי", "מֵאִיר", "דְּאָמַר.", "אַף", "הָמְגַדֵּף", "עוֹבֵר", "בְּלֹא", "תַעֲשֶׂה."]

def words : List String := paragraph2 ++ paragraph3
abbrev readingsOfTheCry (kalleini kalAni : Nat) : Nat := kalleini + kalAni
abbrev blasphemerTransgresses (meirView blessesName : Bool) : Bool := meirView && blessesName

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 2 = ["רַבִּי", "מֵאִיר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 2 = ["אִית", "תַּנָּיֵי"]) ∧
    (a = 1 → b = 1 → readingsOfTheCry a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold readingsOfTheCry
  omega

theorem consequence (m b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 33).take 4 = ["אַף", "הָמְגַדֵּף", "עוֹבֵר", "בְּלֹא"]) ∧
    (blasphemerTransgresses m b = true ↔ m = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

end Talmud.LightAndLoadInTheHangedMansCry
