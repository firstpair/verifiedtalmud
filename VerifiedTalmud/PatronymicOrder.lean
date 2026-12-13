import VerifiedTalmud.Catalog
/-! Jerusalem Shabbat 4:2:8,10. SOURCE: two word orders.
MODEL: map the first span using the local Rav Abba bar Hana spelling
of the catalog key and the second to Hana bar Abba. Keep these distinct
as keys, without deciding if there was a scribal change or two speakers. -/
namespace Talmud.PatronymicOrder
open Catalog

def earlier : List String := ["רַב", "אַבָּא", "בַּר", "חָנָה"]
def later : List String := ["רַב", "חָנָה", "בַּר", "אַבָּא"]

def parts : List String → Option (String × String)
  | ["רַב",a,"בַּר",b] => some (a,b)
  | _ => none

def speaker (s : List String) : Option Person :=
  match parts s with
  | some ("אַבָּא","חָנָה") => some «rabbah-b-hanah»
  | some ("חָנָה","אַבָּא") => some «rav-hana-b-abba»
  | _ => none

theorem both : speaker earlier=some «rabbah-b-hanah» ∧ speaker later=some «rav-hana-b-abba» ∧ «rabbah-b-hanah»≠«rav-hana-b-abba» := by decide

theorem reversal : (parts earlier).map Prod.swap=parts later ∧
    parts earlier ≠ parts later := by decide

theorem noUnordered {α : Type} (key : String → String → α)
    (symm : ∀ a b, key a b=key b a) (resolve : Option α → Option Person)
    (a : resolve ((parts earlier).map (fun (x,y) => key x y))=some «rabbah-b-hanah») :
    resolve ((parts later).map (fun (x,y) => key x y)) ≠ some «rav-hana-b-abba» := by
  rw [← reversal.1,Option.map_map]
  have e : (fun p : String × String => key p.1 p.2) ∘ Prod.swap =
      (fun p : String × String => key p.1 p.2) := by
    funext p
    exact symm _ _
  rw [e,a]
  exact fun h => both.2.2 (Option.some.inj h)

theorem noCycle {α : Type} (f : String → α) (parent : α → α → Prop)
    (asym : ∀ x y, parent x y → ¬parent y x)
    (literal : ∀ xs ∈ [earlier,later], ∀ a b, parts xs=some (a,b) → parent (f b) (f a)) :
    False := by
  have h := literal earlier (by simp) "אַבָּא" "חָנָה" (by decide)
  have k := literal later (by simp) "חָנָה" "אַבָּא" (by decide)
  exact asym _ _ h k

end Talmud.PatronymicOrder
