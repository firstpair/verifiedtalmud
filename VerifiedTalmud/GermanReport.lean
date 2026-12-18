import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GermanReport
open Catalog
set_option autoImplicit false

def explanation (p : Person) (g s : Prop) := p=«rav» ∧ (s ↔ g) ∨ p=«shmuel-(amora)» ∧ (s ↔ ¬g)

def attribution4 : List String := ["מַה", "עִיסְקֵיהּ", "דְּהָדֵין", "כֶּלֶב", "שׁוֹטֶה.", "רַב", "וּשְׁמוּאֵל.", "חַד", "אָמַר.", "רוּחַ", "תְּזָזִית", "עוֹלָה", "עָלָיו.", "וְחוֹרָנָה", "אָמַר.", "אִשָּׁה", "עוֹשָׂה", "כְשָׁפִים", "וּבוֹדֶקֶת", "בּוֹ.", "גֶּרְמָנִי", "עַבְדֵּיהּ", "דְּרִבִּי", "יוּדָן", "נְשִׂיָיא", "נְשָׁכוֹ", "כֶּלֶב", "שׁוֹטֶה", "וְהֶאֱכִילוֹ", "מֵחָצֵר", "כָּבֵד", "שֶׁלּוֹ.", "וְלֹא", "נִתְרַפֶּא", "מִיָּמָיו.", "אַל", "יֹאמַר", "לָךְ", "אָדָם", "שֶׁנְּשָׁכוֹ", "כֶּלֶב", "שׁוֹטֶה", "וְחָיָה.", "שֶׁעֲקָצוֹ", "חֲוַורְבָּר", "וְחָיָה.", "שֶׁבְּעַטָּתוֹ", "פִּרְדָה", "וְחָיָה.", "וּבִלְבַד", "פִרְדָּה", "לְבָנָה."]

def participant (p : Person) : Bool :=
  if p = «germania-of-yehudah-nesia» then decide ((attribution4.drop 20).take 1 = ["גֶּרְמָנִי"]) else
  if p = «yudan-nesiya-germania» then decide ((attribution4.drop 22).take 3 = ["דְּרִבִּי", "יוּדָן", "נְשִׂיָיא"]) else
  false

theorem contrast (g a b : Prop) (x : explanation «rav» g a) (y : explanation «shmuel-(amora)» g b) : (participant «germania-of-yehudah-nesia» = true ∧
     participant «yudan-nesiya-germania» = true) ∧
    ((a ↔ ¬b) ∧ ¬(a ∧ b)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold explanation at *
  grind

theorem exchange (g a b : Prop) (x : explanation «rav» g a) (y : explanation «shmuel-(amora)» g b) : (participant «germania-of-yehudah-nesia» = true ∧
     participant «yudan-nesiya-germania» = true) ∧
    (explanation «rav» (¬g) b ∧ explanation «shmuel-(amora)» (¬g) a) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold explanation at *
  grind

end Talmud.GermanReport
