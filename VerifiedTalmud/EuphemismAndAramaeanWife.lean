import VerifiedTalmud.Catalog
/-! 4:10:6–7. The mishna silences one who circumscribes the incest prohibitions; the Halakhah specifies those of his father and his mother. The first flag marks circumlocution, the second an incest passage. The Aramaic rendering applies the verse to a man who marries a Gentile woman and has children by her: he raises enemies of the Omnipresent. Rebbi Ismael’s name stands with a full stop and is left unnamed. -/
namespace Talmud.EuphemismAndAramaeanWife
open Catalog

def paragraph6 : List String := ["הַמְכַנֶּה", "בָּעֲרָיוֹת.", "בְּעַרְיָיתָא", "דְאָבוֹי", "וּבְעַרְיָיתָא", "דְאִימֵּיהּ."]
def paragraph7 : List String := ["מִזַּרְעֲךָ", "לֹא", "תִּתֵּן", "לְהַעֲבִיר", "לַמּוֹלֶךְ.", "מִן", "זַרְעָךְ", "לָא", "תִתֵּן", "לְאַעְבָּרָא", "בְּאַרְמָיוּתָא.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "זֶה", "שֶׁהוּא", "נוֹשֵׂא", "אֲרָמִית", "וּמַעֲמִיד", "מִמֶּנָּה", "בָנִים", "מַעֲמִיד", "אוֹיְבִים", "לַמָּקוֹם."]

def words : List String := paragraph6 ++ paragraph7
abbrev silenced (circumlocutes incestPassage : Bool) : Bool := circumlocutes && incestPassage
abbrev raisesEnemies (marriesGentile hasChildren : Bool) : Bool := marriesGentile && hasChildren

theorem textualCase (c : Bool) :
    ((words.drop 2).take 3 = ["בְּעַרְיָיתָא", "דְאָבוֹי", "וּבְעַרְיָיתָא"]) ∧
    (silenced true true = true ∧ silenced c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Bool) :
    ((words.drop 20).take 9 = ["זֶה", "שֶׁהוּא", "נוֹשֵׂא", "אֲרָמִית", "וּמַעֲמִיד", "מִמֶּנָּה", "בָנִים", "מַעֲמִיד", "אוֹיְבִים"]) ∧
    (raisesEnemies true true = true ∧ raisesEnemies m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.EuphemismAndAramaeanWife
