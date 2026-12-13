import VerifiedTalmud.Catalog
/-! 3:5:4. Rabbi Akiva and Rabbi Yishmael cite different triples. Under the stated grouping into threes, nine sounds determine exactly three series. An instruction requiring a tekiah while excluding a teruah cannot be satisfied if both predicates are identical. -/
namespace Talmud.AkivaIshmaelTripleSeries
open Catalog

def words : List String := ["מְנַיִין", "שֶׁהֵן", "שָׁלֹשׁ", "שֶׁלְשָׁלֹשׁ", "שָׁלֹשׁ.", "תַּלְמוּד", "לוֹמַר", "יוֹם", "תְּרוּעָה.", "זִכְרוֹן", "תְּרוּעָה.", "שׁוֹפַר", "תְּרוּעָה.", "עַד", "כְּדוֹן", "כְּרִבִּי", "עֲקִיבָה.", "כְּרִבִּי", "יִשְׁמָעֵאל.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "וּתְקַעְתֶּם", "תְּרוּעָה.", "וּתְקַעְתֶּם", "תְּרוּעָה", "שֵׁנִית.", "תְּרוּעָה", "יִתְקְעוּ", "לְמַסְעֵיהֶ‍ם.", "אִין", "תֵּימַר.", "הִיא", "תְקִיעָה", "הִיא", "תְרוּעָה.", "וְהָ‍כְתִיב", "וּבְהַקְהִיל", "אֶת", "הַקָּהָל", "תִּתְקְעוּ", "וְלֹא", "תָרִ‍יעוּ."]

def sounds (series : Nat) := series + series + series

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 15).take 2 = ["כְּרִבִּי", "עֲקִיבָה."]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 20).take 2 = ["רִבִּי", "יִשְׁמָעֵאל."]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 5 = ["מְנַיִין", "שֶׁהֵן", "שָׁלֹשׁ", "שֶׁלְשָׁלֹשׁ", "שָׁלֹשׁ."] ∧
     (words.drop 13).take 9 = ["עַד", "כְּדוֹן", "כְּרִבִּי", "עֲקִיבָה.", "כְּרִבִּי", "יִשְׁמָעֵאל.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל."]) ∧
    (sounds n = 9 ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold sounds
  omega

theorem consequence (t r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 30).take 6 = ["אִין", "תֵּימַר.", "הִיא", "תְקִיעָה", "הִיא", "תְרוּעָה."] ∧
     (words.drop 37).take 6 = ["וּבְהַקְהִיל", "אֶת", "הַקָּהָל", "תִּתְקְעוּ", "וְלֹא", "תָרִ‍יעוּ."]) ∧
    (t = r → ¬ (t = true ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

end Talmud.AkivaIshmaelTripleSeries
