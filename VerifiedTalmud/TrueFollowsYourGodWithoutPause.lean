import VerifiedTalmud.Catalog
/-! 2:2:2. The flags mark that we follow Rebbi Yehudah and that the verses are joined. Rebbi Levi gives his reason for not pausing between “your God” and “true”: “I am the Eternal, your God.” Rebbi Yehudah (רבי יודה) is the Tanna Rabbi Yehudah ben Ilai of the mishna; Rebbi Levi is the Amora. The flags mark that the Shema ends with “your God” and that the next blessing starts with “true.” Jeremiah’s “the Eternal is the true God” joins them, so both together make the joined reading. -/
namespace Talmud.TrueFollowsYourGodWithoutPause
open Catalog

def words : List String := ["הלכה:", "אָמַר", "רִבִּי", "לֵוִי", "טַעֲמֵיהּ", "דְּרִבִּי", "יוּדָה", "אֲנִי", "יי", "אֱלֹהֵיכֶם.", "וּכְתִיב", "וַיי", "אֱלֹהִים", "אֱמֶת."]

abbrev noPause (yehudahView joinedVerses : Bool) : Bool := yehudahView && joinedVerses
abbrev versesJoined (endsYourGod startsTrue : Bool) : Bool := endsYourGod && startsTrue

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 2).take 2 = ["רִבִּי", "לֵוִי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["דְּרִבִּי", "יוּדָה"]) else
  false

theorem textualCase (y j : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 6 = ["טַעֲמֵיהּ", "דְּרִבִּי", "יוּדָה", "אֲנִי", "יי", "אֱלֹהֵיכֶם."]) ∧
    (noPause y j = true ↔ y = true ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases j <;> decide

theorem consequence (e s : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 4 = ["וּכְתִיב", "וַיי", "אֱלֹהִים", "אֱמֶת."]) ∧
    (versesJoined e s = true ↔ e = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.TrueFollowsYourGodWithoutPause
