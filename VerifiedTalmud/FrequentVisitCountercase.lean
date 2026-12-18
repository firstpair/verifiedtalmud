import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 10:6:6. The ruling transmitted from Rav Yehuda following Rabbi Shimon faces an apparent counterexample explained by habitual visits.
MODEL: Test whether a reported separation forces an alternative rule given that regular visits independently suffice in the explanation.
-/
namespace Talmud.FrequentVisitCountercase
open Catalog

def test (v w : Person) (r s a : Prop) := v=«rav-yehudah-b-yechezkel» ∧ w=«shimon-bar-yochai» ∧ ((s → r ∨ a))

def attribution6 : List String := ["אִימִּי", "אָבוֹי", "דִשְׁמוּאֵל", "בַּר", "אִימִּי", "בְשֵׁם", "רַב", "יְהוּדָה.", "הֲלָכָה", "כְרִבִּי", "שִׁמְעוֹן.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "מָנָא", "וָאַפִּיק", "לָהּ.", "דְּהוּא", "סָבַר", "כְּרִבִּי", "יְהוּדָה.", "אֶלָּא", "שֶׁהָיְתָה", "מִתְרַגֶּלֶת", "לָבוֹא", "אֶצְלוֹ."]

def participant (p : Person) : Bool :=
  if p = «the-father-of-samuel-b-immi» then decide ((attribution6.drop 0).take 5 = ["אִימִּי", "אָבוֹי", "דִשְׁמוּאֵל", "בַּר", "אִימִּי"]) else
  if p = «rebbi-samuel-b-immi» then decide ((attribution6.drop 2).take 3 = ["דִשְׁמוּאֵל", "בַּר", "אִימִּי"]) else
  if p = «mana-frequent-visits» then decide ((attribution6.drop 14).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution6.drop 20).take 2 = ["כְּרִבִּי", "יְהוּדָה."]) else
  false

theorem criterion (r s : Prop) :
    (participant «the-father-of-samuel-b-immi» = true ∧
     participant «rebbi-samuel-b-immi» = true ∧
     participant «mana-frequent-visits» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (test «rav-yehudah-b-yechezkel» «shimon-bar-yochai» r s True ∧ ¬test «rav-yehudah-b-yechezkel» «shimon-bar-yochai» r s False ↔ s ∧ ¬r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yehudah-b-yechezkel»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (r a : Prop) :
    (participant «the-father-of-samuel-b-immi» = true ∧
     participant «rebbi-samuel-b-immi» = true ∧
     participant «mana-frequent-visits» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (test «rav-yehudah-b-yechezkel» «shimon-bar-yochai» r True a ∧ test «rav-yehudah-b-yechezkel» «shimon-bar-yochai» r True (¬a) ↔ r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yehudah-b-yechezkel»,«shimon-bar-yochai»] at * <;> grind

end Talmud.FrequentVisitCountercase
