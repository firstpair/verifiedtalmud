import VerifiedTalmud.Catalog
/-! 1:4:3. Each of eating and removal carries a positive and a negative commandment for Rebbi Jehudah; the positive one for eating is the prohibition implied by “seven days you shall eat unleavened bread”. With the positive and negative commandments on removal, the total is four. -/
namespace Talmud.LeavenCommandmentsForRebbiJehudah
open Catalog

def words : List String := ["רִבִּי", "יוּדָה", "אִית", "לֵיהּ", "[עֲשֵׂה", "וְלֹא", "תַעֲשֶׂה", "עַל", "אֲכִילָתוֹ.", "עֲשֵׂה", "וְלֹא", "תַעֲשֶׂה", "עַל", "בִּיעוּרוֹ.", "עֲשֵׂה", "עַל", "אֲכִילָתוֹ.", "שִׁבְעַת", "יָמִים", "תֹּאכַל", "עָלָיו", "מַצּוֹת.", "וְלֹא", "חָמֶץ.", "כָּל", "לֹא", "תַעֲשֶׂה", "שֶׁהוּא", "בָא", "מִכֹּחַ", "עֲשֵׂה.", "עֲשֵׂה.", "לֹא", "תַעֲשֶׂה", "עַל", "אֲכִילָתוֹ.", "לֹא", "תֹאכַל", "עָלָיו", "חָמֵץ.", "עֲשֵׂה", "עַל", "בִּיעוּרוֹ.", "תַּשְׁבִּיתוּ", "שְׂאוֹר.", "לֹא", "תַעֲשֶׂה", "עַל", "בִּיעוּרוֹ.", "שִׁבְעַת", "יָמִים", "שְׂאוֹר", "לֹא", "יִמָּצֵא", "בְּבָתֵּיכֶם."]

abbrev commandments (onEating onRemoval : Bool) : Nat := (if onEating then 2 else 0) + (if onRemoval then 2 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 4 = ["רִבִּי", "יוּדָה", "אִית", "לֵיהּ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 6 = ["כָּל", "לֹא", "תַעֲשֶׂה", "שֶׁהוּא", "בָא", "מִכֹּחַ"]) ∧
    (commandments true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 9 = ["לֹא", "תַעֲשֶׂה", "עַל", "בִּיעוּרוֹ.", "שִׁבְעַת", "יָמִים", "שְׂאוֹר", "לֹא", "יִמָּצֵא"]) ∧
    (commandments true true = 4 ∧ commandments false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeavenCommandmentsForRebbiJehudah
